/-
Kepler.Nli.OxCompact.Masters.PJet2Flat56Sound — Soundness Bridge for Direct 2D `SJet2` (`PJet2Flat56Core`).

Proves `oxCorner2D_gt_poly_flat56`, exact drop-in `FlatCoreV2` (`SJet2`) replacement for
`PJet2Sound.oxCorner2D_gt_poly` (~13.5× faster & ~5.3× lower RSS than legacy `2^-96` `PJet 2`).
Embeds `SBox2`/`SJet2` into `FlatCoreV2`'s `SBox56`/`SJet56` (with coords `2..5` inactive) to
reuse ALL proved `FlatCoreV2Sound` arithmetic, chain-rule, product-rule, `inv`, `sqrt`, `atan`,
and Taylor-2 remainder theorems with zero duplicated calculus.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.OxCompact.Masters.PJet2Flat56Core
public import Kepler.Nli.Certs.OxCompact.Masters.PJet2Sound
public import Kepler.Nli.Engines.LpCompact.FlatCoreV2Sound

@[expose] public section

namespace Kepler.Nli.OxCompact.Masters

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 4000000

/-! ## 1. Embedding `SBox2` / `SJet2` into `FlatCoreV2`'s `SBox56` / `SJet56` -/

private def box2To6 (b : CBox2) : CBox6 :=
  ⟨vec6 (b.lo 0) (b.lo 1) dZero dZero dZero dZero,
   vec6 (b.hi 0) (b.hi 1) dZero dZero dZero dZero⟩

private def embedSBox2 (sb : SBox2) : SBox56 :=
  ⟨⟨sb.c0, sb.c1, .zero, .zero, .zero, .zero⟩,
   ⟨sb.w0, sb.w1, 0, 0, 0, 0⟩,
   ⟨decide (0 < sb.w0), decide (0 < sb.w1), false, false, false, false⟩⟩

private def embedSJet2 : SJet2 → SJet56
  | .const v => .const v
  | .lin v g0 g1 => .lin v ⟨g0, g1, .zero, .zero, .zero, .zero⟩
  | .full v g0 g1 e00 e10 e11 =>
      .full v ⟨g0, g1, .zero, .zero, .zero, .zero⟩
        ⟨⟨e00, e10, e11, .zero, .zero, .zero⟩, none, none, none⟩

private def proj6To2 (x : Fin 6 → ℝ) : Fin 2 → ℝ := vec2 (x 0) (x 1)
private def pull2To6 (f : (Fin 2 → ℝ) → ℝ) : (Fin 6 → ℝ) → ℝ := fun x => f (proj6To2 x)

private def S2Encl (b : CBox2) (f : (Fin 2 → ℝ) → ℝ) (X : SJet2) : Prop :=
  V2Sound.SActiveEncl (embedSBox2 (mkSBox2 b)) (box2To6 b) (pull2To6 f) (embedSJet2 X)

private theorem boxValidB_box2To6 {b : CBox2} (hv : box2ValidB b = true) :
    boxValidB (box2To6 b).lo (box2To6 b).hi = true := by
  unfold box2ValidB at hv; simp only [Bool.and_eq_true] at hv
  unfold boxValidB; rw [List.all_eq_true]; intro i _
  fin_cases i
  · exact hv.1
  · exact hv.2
  · show dZero.le dZero = true; decide
  · show dZero.le dZero = true; decide
  · show dZero.le dZero = true; decide
  · show dZero.le dZero = true; decide

private theorem mkSBox56_box2To6_eq (b : CBox2) :
    mkSBox56 (box2To6 b) = embedSBox2 (mkSBox2 b) := rfl

private theorem embedSBox2_ok {b : CBox2} (hv : box2ValidB b = true) :
    V2Sound.SBoxOk (embedSBox2 (mkSBox2 b)) (box2To6 b) := by
  rw [← mkSBox56_box2To6_eq]; exact V2Sound.mkSBox56_ok (boxValidB_box2To6 hv)

private theorem box2Mem_to_V2 {b : CBox2} {x : Fin 2 → ℝ} (hx : box2Mem b x) :
    V2Sound.boxMemV2 (box2To6 b) (vec6 (x 0) (x 1) 0 0 0 0) := by
  have hd0 : (V2Sound.qrToQ dZero : ℝ) = 0 := by
    change (qrVal dZero : ℝ) = 0; rw [qrVal_eq_div]; dsimp [dZero]; norm_num
  intro i; fin_cases i
  · exact hx 0
  · exact hx 1
  · change (V2Sound.qrToQ dZero : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ (V2Sound.qrToQ dZero : ℝ); rw [hd0]; exact ⟨le_rfl, le_rfl⟩
  · change (V2Sound.qrToQ dZero : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ (V2Sound.qrToQ dZero : ℝ); rw [hd0]; exact ⟨le_rfl, le_rfl⟩
  · change (V2Sound.qrToQ dZero : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ (V2Sound.qrToQ dZero : ℝ); rw [hd0]; exact ⟨le_rfl, le_rfl⟩
  · change (V2Sound.qrToQ dZero : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ (V2Sound.qrToQ dZero : ℝ); rw [hd0]; exact ⟨le_rfl, le_rfl⟩

private theorem sActiveEncl_transfer {box : SBox56} {b : CBox6} {f : (Fin 6 → ℝ) → ℝ}
    {X Y : SJet56} (h : V2Sound.SActiveEncl box b f X)
    (hval : Y.val = X.val)
    (hg : ∀ i : Fin 6, box.a.get i = true → Y.getG i = X.getG i)
    (he : ∀ i j : Fin 6, box.a.get i = true → box.a.get j = true → Y.getE i j = X.getE i j)
    (hc : ∀ v, Y = .const v → ∃ v', X = .const v')
    (hl : ∀ v g, Y = .lin v g → ∃ v' g', X = .lin v' g')
    (hr : ∀ v g e, Y = .full v g e →
      (box.a.a3 = true → e.r3.isSome = true) ∧
      (box.a.a4 = true → e.r4.isSome = true) ∧
      (box.a.a5 = true → e.r5.isSome = true)) :
    V2Sound.SActiveEncl box b f Y where
  diff2 := h.diff2
  v_mem := by rw [hval]; exact h.v_mem
  g_mem := fun i hi => by rw [hg i hi]; exact h.g_mem i hi
  e_mem := fun i j hi hj ξ hξ => by rw [he i j hi hj]; exact h.e_mem i j hi hj ξ hξ
  const_ok := fun v hY => by obtain ⟨v', hX⟩ := hc v hY; exact h.const_ok v' hX
  lin_ok := fun v g hY => by obtain ⟨v', g', hX⟩ := hl v g hY; exact h.lin_ok v' g' hX
  hess_rows := hr

private theorem row0Sum_embed (sb : SBox2) (e00 e10 e11 : SI) :
    row0Sum (embedSBox2 sb).w ⟨⟨e00, e10, e11, .zero, .zero, .zero⟩, none, none, none⟩ =
      s2Row0 sb.w0 sb.w1 e00 e10 := by
  simp [row0Sum, s2Row0, embedSBox2, wAbs]

private theorem row1Sum_embed (sb : SBox2) (e00 e10 e11 : SI) :
    row1Sum (embedSBox2 sb).w ⟨⟨e00, e10, e11, .zero, .zero, .zero⟩, none, none, none⟩ =
      s2Row1 sb.w0 sb.w1 e10 e11 := by
  simp [row1Sum, s2Row1, embedSBox2, wAbs]

private theorem gradSum56_embed (sb : SBox2) (g0 g1 : SI) :
    gradSum56 (embedSBox2 sb).w ⟨g0, g1, .zero, .zero, .zero, .zero⟩ =
      natCeilShift56 (wAbs sb.w0 g0 + wAbs sb.w1 g1) := by
  simp [gradSum56, embedSBox2, wAbs]

private theorem hessErr56_embed (sb : SBox2) (e00 e10 e11 : SI) :
    hessErr56 (embedSBox2 sb) ⟨⟨e00, e10, e11, .zero, .zero, .zero⟩, none, none, none⟩ =
      natCeilShift57 (sb.w0 * s2Row0 sb.w0 sb.w1 e00 e10 + sb.w1 * s2Row1 sb.w0 sb.w1 e10 e11) := by
  dsimp only [hessErr56]
  rw [row0Sum_embed, row1Sum_embed]
  have h0 : (if (embedSBox2 sb).a.a0 = true then (embedSBox2 sb).w.w0 * s2Row0 sb.w0 sb.w1 e00 e10 else 0) =
      sb.w0 * s2Row0 sb.w0 sb.w1 e00 e10 := by
    dsimp only [embedSBox2]
    by_cases h : 0 < sb.w0
    · simp [h]
    · have hw : sb.w0 = 0 := by omega
      simp [hw]
  have h1 : (if (embedSBox2 sb).a.a1 = true then (embedSBox2 sb).w.w1 * s2Row1 sb.w0 sb.w1 e10 e11 else 0) =
      sb.w1 * s2Row1 sb.w0 sb.w1 e10 e11 := by
    dsimp only [embedSBox2]
    by_cases h : 0 < sb.w1
    · simp [h]
    · have hw : sb.w1 = 0 := by omega
      simp [hw]
  have h2 : (if (embedSBox2 sb).a.a2 = true then (embedSBox2 sb).w.w2 *
      row2Sum (embedSBox2 sb).w ⟨⟨e00, e10, e11, .zero, .zero, .zero⟩, none, none, none⟩ else 0) = 0 := rfl
  rw [h0, h1, h2]
  simp only [Nat.add_zero]

private theorem sVB56_embed_lin (sb : SBox2) (v g0 g1 : SI) :
    sVB56 (embedSBox2 sb) (.lin v ⟨g0, g1, .zero, .zero, .zero, .zero⟩) =
      siInflate v (natCeilShift56 (wAbs sb.w0 g0 + wAbs sb.w1 g1)) := by
  simp [sVB56, gradSum56_embed]

private theorem sVB56_embed_full (sb : SBox2) (v g0 g1 e00 e10 e11 : SI) :
    sVB56 (embedSBox2 sb) (.full v ⟨g0, g1, .zero, .zero, .zero, .zero⟩
      ⟨⟨e00, e10, e11, .zero, .zero, .zero⟩, none, none, none⟩) =
      siInflate v (natCeilShift56 (wAbs sb.w0 g0 + wAbs sb.w1 g1) +
        natCeilShift57 (sb.w0 * s2Row0 sb.w0 sb.w1 e00 e10 +
          sb.w1 * s2Row1 sb.w0 sb.w1 e10 e11)) := by
  simp [sVB56, gradSum56_embed, hessErr56_embed]

private theorem siAdd_zero_right (x : SI) : siAdd x .zero = x := by cases x <;> rfl
private theorem siMul56_zero_right (x : SI) : siMul56 x .zero = .zero := by cases x <;> rfl

private theorem sInfl56_embed (sb : SBox2) (X : SJet2) :
    sInfl56 (embedSBox2 sb) (embedSJet2 X) = s2Infl sb X := by
  cases X with
  | const v => rfl
  | lin v g0 g1 => simp [sInfl56, s2Infl, embedSJet2, gradSum56_embed]
  | full v g0 g1 e00 e10 e11 =>
      simp [sInfl56, s2Infl, embedSJet2, gradSum56_embed, hessErr56_embed]

private theorem sVB56_embed (sb : SBox2) (X : SJet2) :
    sVB56 (embedSBox2 sb) (embedSJet2 X) =
      match X with
      | .const v => v
      | .lin v g0 g1 => siInflate v (natCeilShift56 (wAbs sb.w0 g0 + wAbs sb.w1 g1))
      | .full v g0 g1 e00 e10 e11 =>
          siInflate v (natCeilShift56 (wAbs sb.w0 g0 + wAbs sb.w1 g1) +
            natCeilShift57 (sb.w0 * s2Row0 sb.w0 sb.w1 e00 e10 +
                            sb.w1 * s2Row1 sb.w0 sb.w1 e10 e11)) := by
  cases X with
  | const v => rfl
  | lin v g0 g1 => simp [sVB56, embedSJet2, gradSum56_embed]
  | full v g0 g1 e00 e10 e11 =>
      simp [sVB56, embedSJet2, gradSum56_embed, hessErr56_embed]

private theorem s2SlackOk_pos {b : CBox2} (hv : box2ValidB b = true)
    {f : (Fin 2 → ℝ) → ℝ} {X : SJet2} (h : S2Encl b f X)
    (hok : s2SlackOk (mkSBox2 b) X = true) :
    ∀ x, box2Mem b x → 0 < f x := by
  have hok56 : sSlackOk56 (embedSBox2 (mkSBox2 b)) (embedSJet2 X) = true := by
    unfold sSlackOk56; unfold s2SlackOk at hok
    have hval : (embedSJet2 X).val = X.val := by cases X <;> rfl
    rw [hval, sInfl56_embed]; exact hok
  have hpos := V2Sound.sSlackOk56_pos (embedSBox2_ok hv) h hok56
  intro x hx
  have hp := hpos (vec6 (x 0) (x 1) 0 0 0 0) (box2Mem_to_V2 hx)
  have hpr : proj6To2 (vec6 (x 0) (x 1) 0 0 0 0) = x := by funext i; fin_cases i <;> rfl
  change 0 < f (proj6To2 (vec6 (x 0) (x 1) 0 0 0 0)) at hp
  rwa [hpr] at hp

/-! ## 2. Operation Soundness Lemmas (Directly Reusing `FlatCoreV2Sound`) -/

private theorem s2_const {b : CBox2} (k : ℝ) {v : SI} (hv : V2Sound.siMem v k) :
    S2Encl b (fun _ => k) (.const v) :=
  V2Sound.sActiveEncl_const k hv

private theorem s2_var0 {b : CBox2} (hv : box2ValidB b = true) :
    S2Encl b (fun x => x 0)
      (if 0 < (mkSBox2 b).w0 then .lin (mkSBox2 b).c0 siOne56 .zero else .const (mkSBox2 b).c0) := by
  by_cases hw : 0 < (mkSBox2 b).w0
  · simp only [hw, ↓reduceIte]
    have hR : mkCoordS56 (embedSBox2 (mkSBox2 b)) 0 = some (embedSJet2 (.lin (mkSBox2 b).c0 siOne56 .zero)) := by
      simp [mkCoordS56, embedSBox2, embedSJet2, hw]
    exact V2Sound.sActiveEncl_coord (embedSBox2_ok hv) 0 hR
  · simp only [hw, ↓reduceIte]
    have hR : mkCoordS56 (embedSBox2 (mkSBox2 b)) 0 = some (embedSJet2 (.const (mkSBox2 b).c0)) := by
      simp [mkCoordS56, embedSBox2, embedSJet2, hw]
    exact V2Sound.sActiveEncl_coord (embedSBox2_ok hv) 0 hR

private theorem s2_var1 {b : CBox2} (hv : box2ValidB b = true) :
    S2Encl b (fun x => x 1)
      (if 0 < (mkSBox2 b).w1 then .lin (mkSBox2 b).c1 .zero siOne56 else .const (mkSBox2 b).c1) := by
  by_cases hw : 0 < (mkSBox2 b).w1
  · simp only [hw, ↓reduceIte]
    have hR : mkCoordS56 (embedSBox2 (mkSBox2 b)) 1 = some (embedSJet2 (.lin (mkSBox2 b).c1 .zero siOne56)) := by
      simp [mkCoordS56, embedSBox2, embedSJet2, hw]
    exact V2Sound.sActiveEncl_coord (embedSBox2_ok hv) 1 hR
  · simp only [hw, ↓reduceIte]
    have hR : mkCoordS56 (embedSBox2 (mkSBox2 b)) 1 = some (embedSJet2 (.const (mkSBox2 b).c1)) := by
      simp [mkCoordS56, embedSBox2, embedSJet2, hw]
    exact V2Sound.sActiveEncl_coord (embedSBox2_ok hv) 1 hR

private theorem s2_add {b : CBox2} (hv : box2ValidB b = true)
    {f g : (Fin 2 → ℝ) → ℝ} {A B : SJet2} (hA : S2Encl b f A) (hB : S2Encl b g B) :
    S2Encl b (fun x => f x + g x) (s2Add A B) := by
  have h := V2Sound.sActiveEncl_add (embedSBox2_ok hv) hA hB
  have heq : embedSJet2 (s2Add A B) = sAddJet56 (embedSJet2 A) (embedSJet2 B) := by
    cases A <;> cases B <;> rfl
  unfold S2Encl; rw [heq]; exact h

private theorem s2_addC {b : CBox2} (hv : box2ValidB b = true)
    {f : (Fin 2 → ℝ) → ℝ} {A : SJet2} {k : ℝ} {c : SI}
    (hA : S2Encl b f A) (hc : V2Sound.siMem c k) :
    S2Encl b (fun x => f x + k) (s2AddC A c) := by
  have h := s2_add hv hA (s2_const k hc)
  have heq : s2AddC A c = s2Add A (.const c) := by cases A <;> rfl
  rwa [heq]

private theorem s2_sub {b : CBox2} (hv : box2ValidB b = true)
    {f g : (Fin 2 → ℝ) → ℝ} {A B : SJet2} (hA : S2Encl b f A) (hB : S2Encl b g B) :
    S2Encl b (fun x => f x - g x) (s2Sub A B) := by
  have h := V2Sound.sActiveEncl_sub (embedSBox2_ok hv) hA hB
  have heq : embedSJet2 (s2Sub A B) = sSubJet56 (embedSJet2 A) (embedSJet2 B) := by
    cases A <;> cases B <;> rfl
  unfold S2Encl; rw [heq]; exact h

private theorem s2_neg {b : CBox2} (hv : box2ValidB b = true)
    {f : (Fin 2 → ℝ) → ℝ} {A : SJet2} (hA : S2Encl b f A) :
    S2Encl b (fun x => -f x) (s2Neg A) := by
  have h := s2_sub hv (s2_const (0 : ℝ) V2Sound.siMem_zero) hA
  have hfn : (fun x : Fin 2 → ℝ => (0 : ℝ) - f x) = (fun x => -f x) := by funext x; ring
  have heq : s2Sub (.const .zero) A = s2Neg A := by
    have hneg : ∀ x : SI, siSub .zero x = siNeg x := fun x => by cases x <;> rfl
    cases A <;> simp [s2Sub, s2Neg, hneg]
  rw [← hfn, ← heq]; exact h

private theorem s2_mulK {b : CBox2} (hv : box2ValidB b = true)
    {f : (Fin 2 → ℝ) → ℝ} {A : SJet2} {k : ℝ} {c : SI}
    (hA : S2Encl b f A) (hc : V2Sound.siMem c k) :
    S2Encl b (fun x => f x * k) (s2MulK A c) := by
  have h := V2Sound.sActiveEncl_mulK (embedSBox2_ok hv) hA (s2_const (b := b) k hc)
  have heq : embedSJet2 (s2MulK A c) = sMulJetK56 (embedSJet2 A) c := by
    cases c <;> cases A <;> rfl
  unfold S2Encl; rw [heq]; exact h

private theorem s2_sqr {b : CBox2} (hv : box2ValidB b = true)
    {f : (Fin 2 → ℝ) → ℝ} {A : SJet2} (hA : S2Encl b f A) :
    S2Encl b (fun x => f x * f x) (s2Sqr (mkSBox2 b) A) := by
  have h := V2Sound.sActiveEncl_sqr (embedSBox2_ok hv) hA
  set sb := mkSBox2 b
  refine sActiveEncl_transfer h ?_ ?_ ?_ ?_ ?_ ?_
  · cases A <;> rfl
  · intro i hi; cases A <;> fin_cases i <;>
      simp [embedSBox2, SBoxA.get, embedSJet2, sSqrJet56, s2Sqr, SJet56.getG, SVec6.get] at hi ⊢
  · intro i j hi hj
    cases A with
    | const v => rfl
    | lin v g0 g1 =>
        fin_cases i <;> fin_cases j <;>
          simp [embedSBox2, SBoxA.get] at hi hj <;> rfl
    | full v g0 g1 e00 e10 e11 =>
        have hvb := sVB56_embed_full sb v g0 g1 e00 e10 e11
        have hr0 := row0Sum_embed sb e00 e10 e11
        have hr1 := row1Sum_embed sb e00 e10 e11
        fin_cases i <;> fin_cases j <;>
          simp only [embedSBox2, SBoxA.get, Bool.false_eq_true] at hi hj
        all_goals
          dsimp only [embedSJet2, sSqrJet56, s2Sqr, sSqrFullH, SJet56.getE, SHess6.get, sPB56, s2SqE, sSqE56]
          rw [hvb, hr0, hr1]; simp only [sb, embedSBox2, hi, hj, ↓reduceIte]
  · intro v hY; cases A <;> simp [s2Sqr, embedSJet2] at hY; exact ⟨_, rfl⟩
  · intro v g hY; cases A <;> simp [s2Sqr, embedSJet2] at hY
  · intro v g e hY; cases A <;> simp [s2Sqr, embedSJet2] at hY
    all_goals (rcases hY with ⟨_, _, rfl⟩; simp [embedSBox2])

private theorem s2_mul {b : CBox2} (hv : box2ValidB b = true)
    {f g : (Fin 2 → ℝ) → ℝ} {A B : SJet2} (hA : S2Encl b f A) (hB : S2Encl b g B) :
    S2Encl b (fun x => f x * g x) (s2Mul (mkSBox2 b) A B) := by
  have h := V2Sound.sActiveEncl_mulS (embedSBox2_ok hv) hA hB
  set sb := mkSBox2 b
  cases A with
  | const av =>
      have heq : embedSJet2 (s2Mul sb (.const av) B) =
          sMulJetS56 (embedSBox2 sb) (embedSJet2 (.const av)) (embedSJet2 B) := by
        cases av <;> cases B <;> rfl
      unfold S2Encl; rw [heq]; exact h
  | lin av ag0 ag1 =>
      cases B with
      | const bv =>
          have heq : embedSJet2 (s2Mul sb (.lin av ag0 ag1) (.const bv)) =
              sMulJetS56 (embedSBox2 sb) (embedSJet2 (.lin av ag0 ag1)) (embedSJet2 (.const bv)) := by
            cases bv <;> rfl
          unfold S2Encl; rw [heq]; exact h
      | lin bv bg0 bg1 =>
          have heq : embedSJet2 (s2Mul sb (.lin av ag0 ag1) (.lin bv bg0 bg1)) =
              sMulJetS56 (embedSBox2 sb) (embedSJet2 (.lin av ag0 ag1)) (embedSJet2 (.lin bv bg0 bg1)) := rfl
          unfold S2Encl; rw [heq]; exact h
      | full bv bg0 bg1 b00 b10 b11 =>
          have hva := sVB56_embed_lin sb av ag0 ag1
          have hr0 := row0Sum_embed sb b00 b10 b11
          have hr1 := row1Sum_embed sb b00 b10 b11
          refine sActiveEncl_transfer h rfl ?_ ?_ (by simp [s2Mul, embedSJet2])
            (by simp [s2Mul, embedSJet2])
            (by intro v g e hY; simp [s2Mul, embedSJet2] at hY; rcases hY with ⟨_, _, rfl⟩; simp [embedSBox2])
          · intro i hi; fin_cases i <;> simp [embedSBox2, SBoxA.get] at hi <;> rfl
          · intro i j hi hj
            fin_cases i <;> fin_cases j <;>
              (simp only [embedSBox2, SBoxA.get, Bool.false_eq_true] at hi hj
               try (dsimp only [embedSJet2, sMulJetS56, s2Mul, sMulFullH, SJet56.getE, SHess6.get, sPB56, sMulE56, sHessZero, sRow012Zero]
                    rw [hva, hr0, hr1]; simp only [sb, embedSBox2, hi, hj, ↓reduceIte]; rfl))
  | full av ag0 ag1 a00 a10 a11 =>
      cases B with
      | const bv =>
          have heq : embedSJet2 (s2Mul sb (.full av ag0 ag1 a00 a10 a11) (.const bv)) =
              sMulJetS56 (embedSBox2 sb) (embedSJet2 (.full av ag0 ag1 a00 a10 a11)) (embedSJet2 (.const bv)) := by
            cases bv <;> rfl
          unfold S2Encl; rw [heq]; exact h
      | lin bv bg0 bg1 =>
          have hvb := sVB56_embed_lin sb bv bg0 bg1
          have hr0 := row0Sum_embed sb a00 a10 a11
          have hr1 := row1Sum_embed sb a00 a10 a11
          refine sActiveEncl_transfer h rfl ?_ ?_ (by simp [s2Mul, embedSJet2])
            (by simp [s2Mul, embedSJet2])
            (by intro v g e hY; simp [s2Mul, embedSJet2] at hY; rcases hY with ⟨_, _, rfl⟩; simp [embedSBox2])
          · intro i hi; fin_cases i <;> simp [embedSBox2, SBoxA.get] at hi <;> rfl
          · intro i j hi hj
            fin_cases i <;> fin_cases j <;>
              (simp only [embedSBox2, SBoxA.get, Bool.false_eq_true] at hi hj
               try (dsimp only [embedSJet2, sMulJetS56, s2Mul, sMulFullH, SJet56.getE, SHess6.get, sPB56, sMulE56, sHessZero, sRow012Zero]
                    rw [hvb, hr0, hr1]; simp only [sb, embedSBox2, hi, hj, ↓reduceIte]; rfl))
      | full bv bg0 bg1 b00 b10 b11 =>
          have hva := sVB56_embed_full sb av ag0 ag1 a00 a10 a11
          have hvb := sVB56_embed_full sb bv bg0 bg1 b00 b10 b11
          have ha0 := row0Sum_embed sb a00 a10 a11
          have ha1 := row1Sum_embed sb a00 a10 a11
          have hb0 := row0Sum_embed sb b00 b10 b11
          have hb1 := row1Sum_embed sb b00 b10 b11
          refine sActiveEncl_transfer h rfl ?_ ?_ (by simp [s2Mul, embedSJet2])
            (by simp [s2Mul, embedSJet2])
            (by intro v g e hY; simp [s2Mul, embedSJet2] at hY; rcases hY with ⟨_, _, rfl⟩; simp [embedSBox2])
          · intro i hi; fin_cases i <;> simp [embedSBox2, SBoxA.get] at hi <;> rfl
          · intro i j hi hj
            fin_cases i <;> fin_cases j <;>
              (simp only [embedSBox2, SBoxA.get, Bool.false_eq_true] at hi hj
               try (dsimp only [embedSJet2, sMulJetS56, s2Mul, sMulFullH, SJet56.getE, SHess6.get, sPB56, sMulE56, s2MulE]
                    rw [hva, hvb, ha0, ha1, hb0, hb1]; simp only [sb, embedSBox2, hi, hj, ↓reduceIte]))

private theorem s2_unary_transfer {b : CBox2} {f : (Fin 6 → ℝ) → ℝ}
    (A : SJet2) (uV uFv uFb uSb : SI)
    (h56 : V2Sound.SActiveEncl (embedSBox2 (mkSBox2 b)) (box2To6 b) f
      (sUnaryJet56 (embedSBox2 (mkSBox2 b)) (embedSJet2 A) uV uFv uFb uSb)) :
    V2Sound.SActiveEncl (embedSBox2 (mkSBox2 b)) (box2To6 b) f (embedSJet2
      (match A with
       | .const _ => .const uV
       | .lin _ g0 g1 => s2UnaryLin g0 g1 uV uFv uSb
       | .full _ g0 g1 e00 e10 e11 =>
           s2UnaryFull g0 g1 e00 e10 e11
             (s2Row0 (mkSBox2 b).w0 (mkSBox2 b).w1 e00 e10)
             (s2Row1 (mkSBox2 b).w0 (mkSBox2 b).w1 e10 e11) uV uFv uFb uSb)) := by
  set sb := mkSBox2 b
  cases A with
  | const v => exact h56
  | lin v g0 g1 =>
      refine sActiveEncl_transfer h56 rfl ?_ ?_ (by simp [s2UnaryLin, embedSJet2])
        (by simp [s2UnaryLin, embedSJet2])
        (by intro _ _ _ hY; simp [s2UnaryLin, embedSJet2] at hY; rcases hY with ⟨_, _, rfl⟩; simp [embedSBox2])
      · intro i hi; fin_cases i <;> simp [embedSBox2, SBoxA.get] at hi <;> rfl
      · intro i j hi hj
        fin_cases i <;> fin_cases j <;> simp only [embedSBox2, SBoxA.get, Bool.false_eq_true] at hi hj <;> rfl
  | full v g0 g1 e00 e10 e11 =>
      have hr0 := row0Sum_embed sb e00 e10 e11
      have hr1 := row1Sum_embed sb e00 e10 e11
      refine sActiveEncl_transfer h56 rfl ?_ ?_ (by simp [s2UnaryFull, embedSJet2])
        (by simp [s2UnaryFull, embedSJet2])
        (by intro _ _ _ hY; simp [s2UnaryFull, embedSJet2] at hY; rcases hY with ⟨_, _, rfl⟩; simp [embedSBox2])
      · intro i hi; fin_cases i <;> simp [embedSBox2, SBoxA.get] at hi <;> rfl
      · intro i j hi hj
        fin_cases i <;> fin_cases j <;>
          simp only [embedSBox2, SBoxA.get, Bool.false_eq_true] at hi hj
        all_goals
          dsimp only [embedSJet2, sUnaryJet56, s2UnaryFull, sUnaryFullH, SJet56.getE, SHess6.get, sPB56, mulKG, sUEH56]
          rw [hr0, hr1]; simp only [sb, embedSBox2, hi, hj, ↓reduceIte]

private theorem s2_invPos {b : CBox2} (hv : box2ValidB b = true)
    {f : (Fin 2 → ℝ) → ℝ} {A R : SJet2} (hA : S2Encl b f A)
    (hok : s2InvPos (mkSBox2 b) A = some R) :
    S2Encl b (fun x => (f x)⁻¹) R := by
  set sb := mkSBox2 b
  have hvb := sVB56_embed sb A
  cases A with
  | const v =>
      simp only [s2InvPos] at hok
      cases hi : siInvPos56 v with
      | none => simp [hi] at hok
      | some r =>
        simp only [hi, Option.some.injEq] at hok; subst hok
        have h56 : sInvJet56 true (embedSBox2 sb) (embedSJet2 (.const v)) = some (.const r) := by
          simp [sInvJet56, embedSJet2, hi]
        exact (V2Sound.sActiveEncl_inv (embedSBox2_ok hv) hA h56).2
  | lin v g0 g1 =>
      simp only [s2InvPos] at hok
      cases h1 : siInvPos56 v with
      | none => simp [h1] at hok
      | some invV =>
        cases h2 : siInvPos56 (siInflate v (natCeilShift56 (wAbs sb.w0 g0 + wAbs sb.w1 g1))) with
        | none => simp [h1, h2] at hok
        | some invB =>
          simp only [h1, h2, Option.some.injEq] at hok; subst hok
          have h56 : sInvJet56 true (embedSBox2 sb) (embedSJet2 (.lin v g0 g1)) =
              some (sUnaryJet56 (embedSBox2 sb) (embedSJet2 (.lin v g0 g1)) invV
                (siNeg (siMul56 invV invV)) (siNeg (siMul56 invB invB))
                (siDbl (siMul56 (siMul56 invB invB) invB))) := by
            unfold sInvJet56; rw [hvb]; simp [embedSJet2, SJet56.val, h1, h2]
          exact s2_unary_transfer (.lin v g0 g1) _ _ _ _ (V2Sound.sActiveEncl_inv (embedSBox2_ok hv) hA h56).2
  | full v g0 g1 e00 e10 e11 =>
      simp only [s2InvPos] at hok
      cases h1 : siInvPos56 v with
      | none => simp [h1] at hok
      | some invV =>
        cases h2 : siInvPos56 (siInflate v (natCeilShift56 (wAbs sb.w0 g0 + wAbs sb.w1 g1) +
            natCeilShift57 (sb.w0 * s2Row0 sb.w0 sb.w1 e00 e10 + sb.w1 * s2Row1 sb.w0 sb.w1 e10 e11))) with
        | none => simp [h1, h2] at hok
        | some invB =>
          simp only [h1, h2, Option.some.injEq] at hok; subst hok
          have h56 : sInvJet56 true (embedSBox2 sb) (embedSJet2 (.full v g0 g1 e00 e10 e11)) =
              some (sUnaryJet56 (embedSBox2 sb) (embedSJet2 (.full v g0 g1 e00 e10 e11)) invV
                (siNeg (siMul56 invV invV)) (siNeg (siMul56 invB invB))
                (siDbl (siMul56 (siMul56 invB invB) invB))) := by
            unfold sInvJet56; rw [hvb]; simp [embedSJet2, SJet56.val, h1, h2]
          exact s2_unary_transfer (.full v g0 g1 e00 e10 e11) _ _ _ _
            (V2Sound.sActiveEncl_inv (embedSBox2_ok hv) hA h56).2

private theorem s2_sqrt {b : CBox2} (hv : box2ValidB b = true)
    {f : (Fin 2 → ℝ) → ℝ} {p0 p1 p2 p3 : QR} {A R : SJet2} (hA : S2Encl b f A)
    (hok : s2Sqrt (mkSBox2 b) p0 p1 p2 p3 A = some R) :
    S2Encl b (fun x => Real.sqrt (f x)) R := by
  set sb := mkSBox2 b
  have hvb := sVB56_embed sb A
  cases A with
  | const v =>
      simp only [s2Sqrt] at hok
      cases h1 : siSqrtBr56 v p0 p1 with
      | none => simp [h1] at hok
      | some uV =>
        cases h2 : siSqrtBr56 v p2 p3 with
        | none => simp [h1, h2] at hok
        | some uB =>
          cases h3 : siInvPos56 (siDbl uV) with
          | none => simp [h1, h2, h3] at hok
          | some uFv =>
            cases h4 : siInvPos56 (siDbl uB) with
            | none => simp [h1, h2, h3, h4] at hok
            | some uFb =>
              cases h5 : siInvPos56 (siDbl v) with
              | none => simp [h1, h2, h3, h4, h5] at hok
              | some inv2VB =>
                simp only [h1, h2, h3, h4, h5, Option.some.injEq] at hok; subst hok
                have h56 : sSqrtJet56 (embedSBox2 sb) p0 p1 p2 p3 (embedSJet2 (.const v)) =
                    some (.const uV) := by
                  unfold sSqrtJet56; rw [hvb]; simp [embedSJet2, SJet56.val, h1, h2, h3, h4, h5, sUnaryJet56]
                exact (V2Sound.sActiveEncl_sqrt (embedSBox2_ok hv) hA h56).2
  | lin v g0 g1 =>
      simp only [s2Sqrt] at hok
      cases h1 : siSqrtBr56 v p0 p1 with
      | none => simp [h1] at hok
      | some uV =>
        cases h2 : siSqrtBr56 (siInflate v (natCeilShift56 (wAbs sb.w0 g0 + wAbs sb.w1 g1))) p2 p3 with
        | none => simp [h1, h2] at hok
        | some uB =>
          cases h3 : siInvPos56 (siDbl uV) with
          | none => simp [h1, h2, h3] at hok
          | some uFv =>
            cases h4 : siInvPos56 (siDbl uB) with
            | none => simp [h1, h2, h3, h4] at hok
            | some uFb =>
              cases h5 : siInvPos56 (siDbl (siInflate v (natCeilShift56 (wAbs sb.w0 g0 + wAbs sb.w1 g1)))) with
              | none => simp [h1, h2, h3, h4, h5] at hok
              | some inv2VB =>
                simp only [h1, h2, h3, h4, h5, Option.some.injEq] at hok; subst hok
                have h56 : sSqrtJet56 (embedSBox2 sb) p0 p1 p2 p3 (embedSJet2 (.lin v g0 g1)) =
                    some (sUnaryJet56 (embedSBox2 sb) (embedSJet2 (.lin v g0 g1)) uV uFv uFb (siNeg (siMul56 uFb inv2VB))) := by
                  unfold sSqrtJet56; rw [hvb]; simp [embedSJet2, SJet56.val, h1, h2, h3, h4, h5]
                exact s2_unary_transfer (.lin v g0 g1) _ _ _ _ (V2Sound.sActiveEncl_sqrt (embedSBox2_ok hv) hA h56).2
  | full v g0 g1 e00 e10 e11 =>
      simp only [s2Sqrt] at hok
      cases h1 : siSqrtBr56 v p0 p1 with
      | none => simp [h1] at hok
      | some uV =>
        cases h2 : siSqrtBr56 (siInflate v (natCeilShift56 (wAbs sb.w0 g0 + wAbs sb.w1 g1) +
            natCeilShift57 (sb.w0 * s2Row0 sb.w0 sb.w1 e00 e10 + sb.w1 * s2Row1 sb.w0 sb.w1 e10 e11))) p2 p3 with
        | none => simp [h1, h2] at hok
        | some uB =>
          cases h3 : siInvPos56 (siDbl uV) with
          | none => simp [h1, h2, h3] at hok
          | some uFv =>
            cases h4 : siInvPos56 (siDbl uB) with
            | none => simp [h1, h2, h3, h4] at hok
            | some uFb =>
              cases h5 : siInvPos56 (siDbl (siInflate v (natCeilShift56 (wAbs sb.w0 g0 + wAbs sb.w1 g1) +
                  natCeilShift57 (sb.w0 * s2Row0 sb.w0 sb.w1 e00 e10 + sb.w1 * s2Row1 sb.w0 sb.w1 e10 e11)))) with
              | none => simp [h1, h2, h3, h4, h5] at hok
              | some inv2VB =>
                simp only [h1, h2, h3, h4, h5, Option.some.injEq] at hok; subst hok
                have h56 : sSqrtJet56 (embedSBox2 sb) p0 p1 p2 p3 (embedSJet2 (.full v g0 g1 e00 e10 e11)) =
                    some (sUnaryJet56 (embedSBox2 sb) (embedSJet2 (.full v g0 g1 e00 e10 e11)) uV uFv uFb (siNeg (siMul56 uFb inv2VB))) := by
                  unfold sSqrtJet56; rw [hvb]; simp [embedSJet2, SJet56.val, h1, h2, h3, h4, h5]
                exact s2_unary_transfer (.full v g0 g1 e00 e10 e11) _ _ _ _
                  (V2Sound.sActiveEncl_sqrt (embedSBox2_ok hv) hA h56).2

private theorem s2_atan {b : CBox2} (hv : box2ValidB b = true)
    {f : (Fin 2 → ℝ) → ℝ} {A : SJet2} (hA : S2Encl b f A) :
    S2Encl b (fun x => Real.arctan (f x)) (s2Atan (mkSBox2 b) A) := by
  set sb := mkSBox2 b
  have h56 := V2Sound.sActiveEncl_atan (embedSBox2_ok hv) hA (rfl : sAtanJet56 (embedSBox2 sb) (embedSJet2 A) = some _)
  have hvb := sVB56_embed sb A
  cases A with
  | const v => exact h56
  | lin v g0 g1 =>
      have h := s2_unary_transfer (.lin v g0 g1) _ _ _ _ h56
      dsimp only at h
      rw [hvb] at h
      exact h
  | full v g0 g1 e00 e10 e11 =>
      have h := s2_unary_transfer (.full v g0 g1 e00 e10 e11) _ _ _ _ h56
      dsimp only at h
      rw [hvb] at h
      exact h

private theorem s2_addMonSI {b : CBox2} (hv : box2ValidB b = true)
    {f g : (Fin 2 → ℝ) → ℝ} {A M : SJet2} {k : ℝ} {c : SI}
    (hA : S2Encl b f A) (hM : S2Encl b g M) (hc : V2Sound.siMem c k) :
    S2Encl b (fun x => f x + g x * k) (addMonSI A M c) := by
  cases c with
  | zero =>
      have hk : k = 0 := hc
      subst hk; simpa [addMonSI] using hA
  | pos l h => exact s2_add hv hA (s2_mulK hv hM hc)
  | neg l h => exact s2_add hv hA (s2_mulK hv hM hc)
  | mix l h => exact s2_add hv hA (s2_mulK hv hM hc)

/-! ## 3. Constant `siMem` Enclosures -/

private theorem siMem_siPi2 : V2Sound.siMem siPi2 (Real.pi / 2) := by
  obtain ⟨h1, h2⟩ := pi_bounds_real; push_cast at h1 h2
  exact ⟨by norm_num [siPi2, pSNat56]; linarith, by norm_num [siPi2, pSNat56]; linarith⟩

private theorem siMem_siPi4 : V2Sound.siMem siPi4 (Real.pi / 4) := by
  obtain ⟨h1, h2⟩ := pi_bounds_real; push_cast at h1 h2
  exact ⟨by norm_num [siPi4, pSNat56]; linarith, by norm_num [siPi4, pSNat56]; linarith⟩

private theorem siMem_si8Mm1 : V2Sound.siMem si8Mm1 (8 * mm1) := by
  obtain ⟨h1, h2⟩ := mm1_bounds_real
  exact ⟨by norm_num [si8Mm1, pSNat56]; linarith, by norm_num [si8Mm1, pSNat56]; linarith⟩

private theorem siMem_si4Mm1Pi : V2Sound.siMem si4Mm1Pi (4 * mm1 / Real.pi) := by
  obtain ⟨h1, h2⟩ := mm1_bounds_real; obtain ⟨hp1, hp2⟩ := pi_bounds_real
  push_cast at hp1 hp2; have hpi := Real.pi_pos
  exact ⟨by rw [le_div_iff₀ hpi]; norm_num [si4Mm1Pi, pSNat56]; nlinarith,
         by rw [div_le_iff₀ hpi]; norm_num [si4Mm1Pi, pSNat56]; nlinarith⟩

private theorem siMem_siGchi0 : V2Sound.siMem siGchi0 gchi0R := by
  obtain ⟨hm1a, hm1b⟩ := mm1_bounds_real; obtain ⟨hm2a, hm2b⟩ := mm2_bounds_real
  obtain ⟨hp1, hp2⟩ := pi_bounds_real; push_cast at hp1 hp2; have hpi := Real.pi_pos
  have h4a : 4 * (2024161663 / 2000000000 : ℝ) / (314159265358979323847 / 100000000000000000000) ≤ 4 * mm1 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) hpi]; nlinarith
  have h4b : 4 * mm1 / Real.pi ≤ 4 * (5060404461 / 5000000000 : ℝ) / (157079632679489661923 / 50000000000000000000) := by
    rw [div_le_div_iff₀ hpi (by norm_num)]; nlinarith
  have hm2pa : (127072521 / 5000000000 : ℝ) / (314159265358979323847 / 100000000000000000000) ≤ mm2 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) hpi]; nlinarith
  have hm2pb : mm2 / Real.pi ≤ (254145093 / 10000000000 : ℝ) / (157079632679489661923 / 50000000000000000000) := by
    rw [div_le_div_iff₀ hpi (by norm_num)]; nlinarith
  unfold V2Sound.siMem gchi0R
  exact ⟨by norm_num [siGchi0, pSNat56] at h4a hm2pb ⊢; linarith,
         by norm_num [siGchi0, pSNat56] at h4b hm2pa ⊢; linarith⟩

private theorem siMem_siGchi1 : V2Sound.siMem siGchi1 gchi1R := by
  obtain ⟨hm2a, hm2b⟩ := mm2_bounds_real; obtain ⟨hp1, hp2⟩ := pi_bounds_real
  push_cast at hp1 hp2; have hpi := Real.pi_pos
  have hm2pa : (127072521 / 5000000000 : ℝ) / (314159265358979323847 / 100000000000000000000) ≤ mm2 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) hpi]; nlinarith
  have hm2pb : mm2 / Real.pi ≤ (254145093 / 10000000000 : ℝ) / (157079632679489661923 / 50000000000000000000) := by
    rw [div_le_div_iff₀ hpi (by norm_num)]; nlinarith
  unfold V2Sound.siMem gchi1R
  exact ⟨by norm_num [siGchi1, pSNat56] at hm2pa ⊢; linarith,
         by norm_num [siGchi1, pSNat56] at hm2pb ⊢; linarith⟩

private theorem siMem_siTwo : V2Sound.siMem siTwo56 (2 : ℝ) := by
  unfold V2Sound.siMem siTwo56 pSNat56; norm_num
private theorem siMem_siThree : V2Sound.siMem siThree56 (3 : ℝ) := by
  unfold V2Sound.siMem siThree56 pSNat56; norm_num
private theorem siMem_siFour : V2Sound.siMem siFour56 (4 : ℝ) := by
  unfold V2Sound.siMem siFour56 pSNat56; norm_num
private theorem siMem_siHalf : V2Sound.siMem siHalf56 (1 / 2 : ℝ) := by
  unfold V2Sound.siMem siHalf56 pSNat56; norm_num
private theorem siMem_siNegHalf : V2Sound.siMem siNegHalf56 (-(1 / 2 : ℝ)) := by
  unfold V2Sound.siMem siNegHalf56 pSNat56; norm_num
private theorem siMem_siNegOne : V2Sound.siMem siNegOne56 (-1 : ℝ) := by
  unfold V2Sound.siMem siNegOne56 pSNat56; norm_num
private theorem siMem_siOne12 : V2Sound.siMem siOne12 (1 / 12 : ℝ) := by
  have h := V2Sound.siMem_packQR56 ⟨1, 11⟩
  have hq : (V2Sound.qrToQ ⟨1, 11⟩ : ℝ) = 1 / 12 := by
    change (qrVal ⟨1, 11⟩ : ℝ) = 1 / 12; rw [qrVal_eq_div]; norm_num
  rwa [hq] at h
private theorem siMem_siOne24 : V2Sound.siMem siOne24 (1 / 24 : ℝ) := by
  have h := V2Sound.siMem_packQR56 ⟨1, 23⟩
  have hq : (V2Sound.qrToQ ⟨1, 23⟩ : ℝ) = 1 / 24 := by
    change (qrVal ⟨1, 23⟩ : ℝ) = 1 / 24; rw [qrVal_eq_div]; norm_num
  rwa [hq] at h

private theorem siMem_packQRVal (q : QR) : V2Sound.siMem (siPackQR56 q) (qrVal q : ℝ) :=
  V2Sound.siMem_packQR56 q

/-! ## 4. Direct Soundness of `evalDih2D`, `evalPoly2DS2`, and `evalOxCorner2DPacked` -/

private theorem s2_congr {b : CBox2} {f g : (Fin 2 → ℝ) → ℝ} {X : SJet2}
    (h : S2Encl b f X) (heq : ∀ x, f x = g x) : S2Encl b g X := by
  have hfg : f = g := funext heq
  rwa [← hfg]

private theorem evalDih2D_sound {b : CBox2} (hv : box2ValidB b = true)
    {fS f2sqD fy1 fx1 fx2 fx3 fx4 fx5 fx6 : (Fin 2 → ℝ) → ℝ}
    {jS j2sqD jy1 jx1 jx2 jx3 jx4 jx5 jx6 R : SJet2} (shifted : Bool)
    (hS : S2Encl b fS jS) (h2sqD : S2Encl b f2sqD j2sqD) (hy1 : S2Encl b fy1 jy1)
    (hx1 : S2Encl b fx1 jx1) (hx2 : S2Encl b fx2 jx2) (hx3 : S2Encl b fx3 jx3)
    (hx4 : S2Encl b fx4 jx4) (hx5 : S2Encl b fx5 jx5) (hx6 : S2Encl b fx6 jx6)
    (hok : evalDih2D (mkSBox2 b) jS j2sqD jy1 jx1 jx2 jx3 jx4 jx5 jx6 shifted = some R) :
    let fd4 := fun x => (fx5 x - fx3 x) * (fx2 x - fx6 x) +
      fx1 x * (fS x - fx1 x * 2 - fx4 x * 3)
    let ft := fun x => (-fd4 x) * (fy1 x * f2sqD x)⁻¹
    S2Encl b (fun x =>
      if !shifted then Real.arctan (ft x) + Real.pi / 2
      else Real.arctan ((ft x + 1) * (1 - ft x)⁻¹) + Real.pi / 4) R := by
  unfold evalDih2D at hok
  have hd4 : S2Encl b (fun x => (fx5 x - fx3 x) * (fx2 x - fx6 x) +
      fx1 x * (fS x - fx1 x * 2 - fx4 x * 3))
      (s2Add (s2Mul (mkSBox2 b) (s2Sub jx5 jx3) (s2Sub jx2 jx6))
        (s2Mul (mkSBox2 b) jx1 (s2Sub (s2Sub jS (s2MulK jx1 siTwo56)) (s2MulK jx4 siThree56)))) :=
    s2_add hv (s2_mul hv (s2_sub hv hx5 hx3) (s2_sub hv hx2 hx6))
      (s2_mul hv hx1 (s2_sub hv (s2_sub hv hS (s2_mulK hv hx1 siMem_siTwo)) (s2_mulK hv hx4 siMem_siThree)))
  cases hinv : s2InvPos (mkSBox2 b) (s2Mul (mkSBox2 b) jy1 j2sqD) with
  | none => simp [hinv] at hok
  | some invDen =>
    simp only [hinv] at hok
    have hinvE := s2_invPos hv (s2_mul hv hy1 h2sqD) hinv
    have htE := s2_mul hv (s2_neg hv hd4) hinvE
    cases shifted with
    | false =>
        simp only [Bool.not_false, ↓reduceIte, Option.some.injEq] at hok; subst hok
        simpa only [Bool.not_false, ↓reduceIte] using s2_addC hv (s2_atan hv htE) siMem_siPi2
    | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        cases hinv2 : s2InvPos (mkSBox2 b) (s2Sub (.const siOne56)
            (s2Mul (mkSBox2 b) (s2Neg (s2Add (s2Mul (mkSBox2 b) (s2Sub jx5 jx3) (s2Sub jx2 jx6))
              (s2Mul (mkSBox2 b) jx1 (s2Sub (s2Sub jS (s2MulK jx1 siTwo56)) (s2MulK jx4 siThree56))))) invDen)) with
        | none => simp [hinv2] at hok
        | some inv1mt =>
          simp only [hinv2, Option.some.injEq] at hok; subst hok
          have hinv2E := s2_invPos hv (s2_sub hv (s2_const (1 : ℝ) V2Sound.siMem_one) htE) hinv2
          have huE := s2_mul hv (s2_addC hv htE V2Sound.siMem_one) hinv2E
          exact s2_addC hv (s2_atan hv huE) siMem_siPi4

private theorem evalPoly2DS2_sound {b : CBox2} (hv : box2ValidB b = true) (p : Poly2D)
    {jy0 jy3 : SJet2} (hy0 : S2Encl b (fun x => x 0) jy0) (hy3 : S2Encl b (fun x => x 1) jy3) :
    S2Encl b (fun x => evalPoly2D p (x 0) (x 1)) (evalPoly2DS2 (mkSBox2 b) (packPoly2D p) jy0 jy3) := by
  unfold evalPoly2DS2 packPoly2D
  have hu1 := s2_sub hv hy0 (s2_const (b := b) _ (siMem_packQRVal p.m1))
  have hu4 := s2_sub hv hy3 (s2_const (b := b) _ (siMem_packQRVal p.m4))
  have hq5 := s2_const (b := b) _ (siMem_packQRVal p.c50)
  have hq4 := s2_addMonSI hv (s2_const (b := b) _ (siMem_packQRVal p.c40)) hu4 (siMem_packQRVal p.c41)
  have hq3 := s2_addC hv (s2_mul hv hu4 (s2_addMonSI hv (s2_const (b := b) _ (siMem_packQRVal p.c31)) hu4 (siMem_packQRVal p.c32))) (siMem_packQRVal p.c30)
  have hq2 := s2_addC hv (s2_mul hv hu4 (s2_addC hv (s2_mul hv hu4 (s2_addMonSI hv (s2_const (b := b) _ (siMem_packQRVal p.c22)) hu4 (siMem_packQRVal p.c23))) (siMem_packQRVal p.c21))) (siMem_packQRVal p.c20)
  have hq1 := s2_addC hv (s2_mul hv hu4 (s2_addC hv (s2_mul hv hu4 (s2_addC hv (s2_mul hv hu4 (s2_addMonSI hv (s2_const (b := b) _ (siMem_packQRVal p.c13)) hu4 (siMem_packQRVal p.c14))) (siMem_packQRVal p.c12))) (siMem_packQRVal p.c11))) (siMem_packQRVal p.c10)
  have hq0 := s2_addC hv (s2_mul hv hu4 (s2_addC hv (s2_mul hv hu4 (s2_addC hv (s2_mul hv hu4 (s2_addC hv (s2_mul hv hu4 (s2_addMonSI hv (s2_const (b := b) _ (siMem_packQRVal p.c04)) hu4 (siMem_packQRVal p.c05))) (siMem_packQRVal p.c03))) (siMem_packQRVal p.c02))) (siMem_packQRVal p.c01))) (siMem_packQRVal p.c00)
  have hres := s2_add hv hq0 (s2_mul hv hu1 (s2_add hv hq1 (s2_mul hv hu1 (s2_add hv hq2 (s2_mul hv hu1 (s2_add hv hq3 (s2_mul hv hu1 (s2_add hv hq4 (s2_mul hv hu1 hq5)))))))))
  refine s2_congr hres fun x => ?_
  unfold evalPoly2D; ring

private theorem dih_formula_eq_gen (y1 y2 y3 y4 y5 y6 S D : ℝ) (shifted : Bool)
    (hy1 : 0 < y1) (hDpos : 0 < D)
    (hS : S = y1 * y1 + y2 * y2 + y3 * y3 + y4 * y4 + y5 * y5 + y6 * y6)
    (hD : deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) = D)
    (hsh : shifted = true →
      -deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) /
        (2 * y1 * Real.sqrt D) < 1) :
    let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
    let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
    let d4 := (x5 - x3) * (x2 - x6) + x1 * (S - x1 * 2 - x4 * 3)
    let t := (-d4) * (y1 * (Real.sqrt D * 2))⁻¹
    (if !shifted then Real.arctan t + Real.pi / 2
     else Real.arctan ((t + 1) * (1 - t)⁻¹) + Real.pi / 4) =
    dihY y1 y2 y3 y4 y5 y6 := by
  dsimp only
  have hD_k : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    rw [hD]; exact hDpos
  have hsq : Real.sqrt (4 * (y1 * y1) * D) = 2 * y1 * Real.sqrt D := by
    have h4 : (4 : ℝ) * (y1 * y1) = (2 * y1) ^ 2 := by ring
    rw [h4, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  have hd4' : (y5 * y5 - y3 * y3) * (y2 * y2 - y6 * y6) +
      y1 * y1 * (S - y1 * y1 * 2 - y4 * y4 * 3) =
      deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    rw [hS]; unfold deltaX4; ring
  have ht_eq : (-((y5 * y5 - y3 * y3) * (y2 * y2 - y6 * y6) +
        y1 * y1 * (S - y1 * y1 * 2 - y4 * y4 * 3))) * (y1 * (Real.sqrt D * 2))⁻¹ =
      -deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) /
        Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) := by
    rw [hd4', div_eq_mul_inv, hD, hsq]; ring
  rw [dihY_eq_atn hy1 hD_k]
  cases shifted with
  | false =>
      simp only [Bool.not_false, ↓reduceIte]
      rw [ht_eq]; ring
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have ht1 : (-((y5 * y5 - y3 * y3) * (y2 * y2 - y6 * y6) +
          y1 * y1 * (S - y1 * y1 * 2 - y4 * y4 * 3))) * (y1 * (Real.sqrt D * 2))⁻¹ < 1 := by
        rw [ht_eq, hD, hsq]
        have := hsh rfl
        simpa [mul_assoc, mul_comm, mul_left_comm] using this
      have hshift := arctan_shift_lo ht1
      rw [div_eq_mul_inv] at ht_eq
      rw [← ht_eq]
      linarith

private theorem dih_formula_eq (cfg : Poly2DCfg) (root : CBox2)
    (hroot : OxRootCond (cornerOxCfg cfg) (embedCornerBox6 cfg root))
    (k : Nat) (hk : k < 6) (shifted : Bool) (x : Fin 2 → ℝ) (hx : box2Mem root x) :
    let y : Fin 6 → ℝ := embedY cfg x
    let (i1, i2, i3, i4, i5, i6) := dihPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then y ⟨j, h⟩ else 0
    let y1 := p i1; let y2 := p i2; let y3 := p i3
    let y4 := p i4; let y5 := p i5; let y6 := p i6
    let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
    let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
    let S := y 0 * y 0 + y 3 * y 3 + (y 1 * y 1 + y 2 * y 2 + (y 4 * y 4 + y 5 * y 5))
    let d4 := (x5 - x3) * (x2 - x6) + x1 * (S - x1 * 2 - x4 * 3)
    let t := (-d4) * (y1 * (Real.sqrt (deltaXY y) * 2))⁻¹
    (if !shifted then Real.arctan t + Real.pi / 2
     else Real.arctan ((t + 1) * (1 - t)⁻¹) + Real.pi / 4) =
    dihYPerm k y := by
  intro y
  have hy_mem : (embedCornerBox6 cfg root).mem y := embedY_mem_box6 hx
  have hD50 := hroot.delta_ge50 y hy_mem
  have hDpos : (0 : ℝ) < deltaXY y := by unfold deltaXY; linarith
  have hsh := hroot.shift_ok y hy_mem k hk
  have hy_pos : ∀ j : Fin 6, 0 < y j := hroot.coord_pos y hy_mem
  match k with
  | 0 =>
      exact dih_formula_eq_gen (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) _ (deltaXY y) shifted
        (hy_pos 0) hDpos (by ring) (by unfold deltaXY deltaX; ring)
        (fun _ => by simpa [dihPerm, deltaXY, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hsh)
  | 1 =>
      exact dih_formula_eq_gen (y 1) (y 2) (y 0) (y 4) (y 5) (y 3) _ (deltaXY y) shifted
        (hy_pos 1) hDpos (by ring) (by unfold deltaXY deltaX; ring)
        (fun _ => by simpa [dihPerm, deltaXY, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hsh)
  | 2 =>
      exact dih_formula_eq_gen (y 2) (y 0) (y 1) (y 5) (y 3) (y 4) _ (deltaXY y) shifted
        (hy_pos 2) hDpos (by ring) (by unfold deltaXY deltaX; ring)
        (fun _ => by simpa [dihPerm, deltaXY, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hsh)
  | 3 =>
      exact dih_formula_eq_gen (y 3) (y 2) (y 4) (y 0) (y 5) (y 1) _ (deltaXY y) shifted
        (hy_pos 3) hDpos (by ring) (by unfold deltaXY deltaX; ring)
        (fun _ => by simpa [dihPerm, deltaXY, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hsh)
  | 4 =>
      exact dih_formula_eq_gen (y 4) (y 0) (y 5) (y 1) (y 3) (y 2) _ (deltaXY y) shifted
        (hy_pos 4) hDpos (by ring) (by unfold deltaXY deltaX; ring)
        (fun _ => by simpa [dihPerm, deltaXY, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hsh)
  | 5 =>
      exact dih_formula_eq_gen (y 5) (y 0) (y 4) (y 2) (y 3) (y 1) _ (deltaXY y) shifted
        (hy_pos 5) hDpos (by ring) (by unfold deltaXY deltaX; ring)
        (fun _ => by simpa [dihPerm, deltaXY, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hsh)
  | _ + 6 => omega

private theorem lm_weight_eq (gHalf isLin : Bool) (yv : ℝ)
    (hlm : isLin = true → yv ≤ 2 * h0) (hlm_gt : isLin = false → 2 * h0 ≤ yv) :
    (if !isLin then (4 * mm1 / Real.pi) * (if gHalf then -(1 / 2 : ℝ) else -1)
     else (yv * gchi1R + gchi0R) * (if gHalf then -(1 / 2 : ℝ) else -1)) =
    -(if gHalf then (1 / 2 : ℝ) else 1) * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (yv / 2)) := by
  cases isLin with
  | false =>
      have hge : 2 * h0 ≤ yv := hlm_gt rfl
      rw [lmfun_eq_zero' (by linarith)]
      cases gHalf
      · simp
      · simp; ring
  | true =>
      have hle : yv ≤ 2 * h0 := hlm rfl
      have hg := gchi_eq_lin (y := yv) (by linarith)
      have h1 : yv * gchi1R + gchi0R = 4 * mm1 / Real.pi - 8 * mm2 / Real.pi * lmfun (yv / 2) := by
        rw [← hg]; unfold gchi gchi0R gchi1R; ring
      rw [h1]; cases gHalf
      · simp
      · simp; ring

theorem checkLeaf2DFlat56_sound {cfg : Poly2DCfg} {root : CBox2}
    (hroot : OxRootCond (cornerOxCfg cfg) (embedCornerBox6 cfg root))
    {lf : Leaf2D} (hchk : checkLeaf2DFlat56 cfg root lf = true) :
    ∀ x, box2Mem (leaf2DBox lf) x →
      evalPoly2D cfg.poly (x 0) (x 1) < oxGenFCfg (cornerOxCfg cfg) (embedY cfg x) := by
  unfold checkLeaf2DFlat56 checkLeaf2DPacked at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hsub, hval⟩, hok⟩ := hchk
  set b := leaf2DBox lf
  set sb := mkSBox2 b
  set pk := packPoly2DCfg cfg
  cases hr : evalOxCorner2DPacked pk sb lf with
  | none => simp [hr] at hok
  | some r =>
    simp only [hr] at hok
    have hsub_mem : ∀ x, box2Mem b x → box2Mem root x := by
      intro x hx i
      unfold box2SubB at hsub; simp only [Bool.and_eq_true] at hsub
      have hxi := hx i
      fin_cases i
      · have hlo : (qrVal (root.lo 0) : ℝ) ≤ (qrVal (b.lo 0) : ℝ) := by exact_mod_cast (qrVal_le _ _).mp hsub.1.1.1
        have hhi : (qrVal (b.hi 0) : ℝ) ≤ (qrVal (root.hi 0) : ℝ) := by exact_mod_cast (qrVal_le _ _).mp hsub.1.1.2
        exact ⟨le_trans hlo hxi.1, le_trans hxi.2 hhi⟩
      · have hlo : (qrVal (root.lo 1) : ℝ) ≤ (qrVal (b.lo 1) : ℝ) := by exact_mod_cast (qrVal_le _ _).mp hsub.1.2
        have hhi : (qrVal (b.hi 1) : ℝ) ≤ (qrVal (root.hi 1) : ℝ) := by exact_mod_cast (qrVal_le _ _).mp hsub.2
        exact ⟨le_trans hlo hxi.1, le_trans hxi.2 hhi⟩
    -- Build S2Encl bottom-up following `evalOxCorner2DPacked`
    unfold evalOxCorner2DPacked at hr
    dsimp only [pk, packPoly2DCfg] at hr
    set w2R : ℝ := (qrVal cfg.w2 : ℝ); set w3R : ℝ := (qrVal cfg.w3 : ℝ)
    set w5R : ℝ := (qrVal cfg.w5 : ℝ); set w6R : ℝ := (qrVal cfg.w6 : ℝ)
    set gR : ℝ := if cfg.gHalf then 1 / 2 else 1
    set negGR : ℝ := if cfg.gHalf then -(1 / 2) else -1
    set cVolR : ℝ := if cfg.gHalf then 1 / 24 else 1 / 12
    have hcVol : V2Sound.siMem (if cfg.gHalf then siOne24 else siOne12) cVolR := by
      cases h : cfg.gHalf <;> simp only [cVolR, h, Bool.false_eq_true, ↓reduceIte]
      · exact siMem_siOne12
      · exact siMem_siOne24
    have hcG : V2Sound.siMem (if cfg.gHalf then siHalf56 else siOne56) gR := by
      cases h : cfg.gHalf <;> simp only [gR, h, Bool.false_eq_true, ↓reduceIte]
      · exact V2Sound.siMem_one
      · exact siMem_siHalf
    have hnegG : V2Sound.siMem (if cfg.gHalf then siNegHalf56 else siNegOne56) negGR := by
      cases h : cfg.gHalf <;> simp only [negGR, h, Bool.false_eq_true, ↓reduceIte]
      · exact siMem_siNegOne
      · exact siMem_siNegHalf
    have hy1m := siMem_packQRVal cfg.w2
    have hy2m := siMem_packQRVal cfg.w3
    have hy4m := siMem_packQRVal cfg.w5
    have hy5m := siMem_packQRVal cfg.w6
    have hx1m := V2Sound.siMem_mul56 hy1m hy1m
    have hx2m := V2Sound.siMem_mul56 hy2m hy2m
    have hx4m := V2Sound.siMem_mul56 hy4m hy4m
    have hx5m := V2Sound.siMem_mul56 hy5m hy5m
    have hy0E := s2_var0 hval
    have hy1E := s2_const (b := b) w2R hy1m
    have hy2E := s2_const (b := b) w3R hy2m
    have hy3E := s2_var1 hval
    have hy4E := s2_const (b := b) w5R hy4m
    have hy5E := s2_const (b := b) w6R hy5m
    have hx0E := s2_sqr hval hy0E
    have hx1E := s2_const (b := b) (w2R * w2R) hx1m
    have hx2E := s2_const (b := b) (w3R * w3R) hx2m
    have hx3E := s2_sqr hval hy3E
    have hx4E := s2_const (b := b) (w5R * w5R) hx4m
    have hx5E := s2_const (b := b) (w6R * w6R) hx5m
    have ha1E := s2_sub hval (s2_const (b := b) (w2R * w2R + w3R * w3R) (V2Sound.siMem_add hx1m hx2m)) hx3E
    have ha2E := s2_sub hval (s2_addC hval hx0E hx2m) hx4E
    have ha3E := s2_sub hval (s2_addC hval hx0E hx1m) hx5E
    have hdeltaE := s2_add hval
      (s2_sub hval (s2_sub hval (s2_sub hval
        (s2_mulK hval (s2_mulK hval hx0E siMem_siFour) (V2Sound.siMem_mul56 hx1m hx2m))
        (s2_mul hval hx0E (s2_sqr hval ha1E)))
        (s2_mulK hval (s2_sqr hval ha2E) hx1m))
        (s2_mulK hval (s2_sqr hval ha3E) hx2m))
      (s2_mul hval (s2_mul hval ha1E ha2E) ha3E)
    have hdeltaE' := s2_congr hdeltaE (g := fun x => deltaXY (embedY cfg x)) (fun x => by
      unfold deltaXY deltaX embedY vec6; ring)
    -- Destructure s2Sqrt and the 6 evalDih2D matches
    let jy0 := if 0 < sb.w0 then SJet2.lin sb.c0 siOne56 .zero else SJet2.const sb.c0
    let jy1 := SJet2.const (siPackQR56 cfg.w2)
    let jy2 := SJet2.const (siPackQR56 cfg.w3)
    let jy3 := if 0 < sb.w1 then SJet2.lin sb.c1 .zero siOne56 else SJet2.const sb.c1
    let jy4 := SJet2.const (siPackQR56 cfg.w5)
    let jy5 := SJet2.const (siPackQR56 cfg.w6)
    let jx0 := s2Sqr sb jy0
    let jx1 := SJet2.const (siMul56 (siPackQR56 cfg.w2) (siPackQR56 cfg.w2))
    let jx2 := SJet2.const (siMul56 (siPackQR56 cfg.w3) (siPackQR56 cfg.w3))
    let jx3 := s2Sqr sb jy3
    let jx4 := SJet2.const (siMul56 (siPackQR56 cfg.w5) (siPackQR56 cfg.w5))
    let jx5 := SJet2.const (siMul56 (siPackQR56 cfg.w6) (siPackQR56 cfg.w6))
    let ja1 := s2Sub (SJet2.const (siAdd (siMul56 (siPackQR56 cfg.w2) (siPackQR56 cfg.w2))
      (siMul56 (siPackQR56 cfg.w3) (siPackQR56 cfg.w3)))) jx3
    let ja2 := s2Sub (s2AddC jx0 (siMul56 (siPackQR56 cfg.w3) (siPackQR56 cfg.w3))) jx4
    let ja3 := s2Sub (s2AddC jx0 (siMul56 (siPackQR56 cfg.w2) (siPackQR56 cfg.w2))) jx5
    let jdelta := s2Add
      (s2Sub (s2Sub (s2Sub
        (s2MulK (s2MulK jx0 siFour56)
          (siMul56 (siMul56 (siPackQR56 cfg.w2) (siPackQR56 cfg.w2))
            (siMul56 (siPackQR56 cfg.w3) (siPackQR56 cfg.w3))))
        (s2Mul sb jx0 (s2Sqr sb ja1)))
        (s2MulK (s2Sqr sb ja2) (siMul56 (siPackQR56 cfg.w2) (siPackQR56 cfg.w2))))
        (s2MulK (s2Sqr sb ja3) (siMul56 (siPackQR56 cfg.w3) (siPackQR56 cfg.w3))))
      (s2Mul sb (s2Mul sb ja1 ja2) ja3)
    cases hsq : s2Sqrt sb lf.s0 lf.s1 lf.s2 lf.s3 jdelta with
    | none => simp only [jdelta, ja1, ja2, ja3, jx0, jx3, jx4, jx5, jy0, jy3] at hsq; simp [hsq] at hr
    | some sqD =>
      have hsq' : s2Sqrt sb lf.s0 lf.s1 lf.s2 lf.s3 jdelta = some sqD := hsq
      simp only [jdelta, ja1, ja2, ja3, jx0, jx3, jx4, jx5, jy0, jy3] at hsq
      simp only [hsq] at hr
      have hsqE := s2_sqrt hval hdeltaE' hsq'
      have hSE := s2_addC hval (s2_add hval hx0E hx3E)
        (V2Sound.siMem_add (V2Sound.siMem_add hx1m hx2m) (V2Sound.siMem_add hx4m hx5m))
      have h2sqE := s2_mulK hval hsqE siMem_siTwo
      let jS := s2AddC (s2Add jx0 jx3)
        (siAdd (siAdd (siMul56 (siPackQR56 cfg.w2) (siPackQR56 cfg.w2))
          (siMul56 (siPackQR56 cfg.w3) (siPackQR56 cfg.w3)))
          (siAdd (siMul56 (siPackQR56 cfg.w5) (siPackQR56 cfg.w5))
            (siMul56 (siPackQR56 cfg.w6) (siPackQR56 cfg.w6))))
      let j2sq := s2MulK sqD siTwo56
      cases hd0 : evalDih2D sb jS j2sq jy0 jx0 jx1 jx2 jx3 jx4 jx5 (sigBit lf.sig 0) with
      | none => simp only [jS, j2sq, jy0, jx0, jx1, jx2, jx3, jx4, jx5, jy3] at hd0; simp [hd0] at hr
      | some d0 =>
      cases hd1 : evalDih2D sb jS j2sq jy1 jx1 jx2 jx0 jx4 jx5 jx3 (sigBit lf.sig 1) with
      | none => simp only [jS, j2sq, jy0, jy1, jx0, jx1, jx2, jx3, jx4, jx5, jy3] at hd0 hd1; simp [hd0, hd1] at hr
      | some d1 =>
      cases hd2 : evalDih2D sb jS j2sq jy2 jx2 jx0 jx1 jx5 jx3 jx4 (sigBit lf.sig 2) with
      | none => simp only [jS, j2sq, jy0, jy1, jy2, jx0, jx1, jx2, jx3, jx4, jx5, jy3] at hd0 hd1 hd2; simp [hd0, hd1, hd2] at hr
      | some d2 =>
      cases hd3 : evalDih2D sb jS j2sq jy3 jx3 jx2 jx4 jx0 jx5 jx1 (sigBit lf.sig 3) with
      | none => simp only [jS, j2sq, jy0, jy1, jy2, jy3, jx0, jx1, jx2, jx3, jx4, jx5] at hd0 hd1 hd2 hd3; simp [hd0, hd1, hd2, hd3] at hr
      | some d3 =>
      cases hd4 : evalDih2D sb jS j2sq jy4 jx4 jx0 jx5 jx1 jx3 jx2 (sigBit lf.sig 4) with
      | none => simp only [jS, j2sq, jy0, jy1, jy2, jy3, jy4, jx0, jx1, jx2, jx3, jx4, jx5] at hd0 hd1 hd2 hd3 hd4; simp [hd0, hd1, hd2, hd3, hd4] at hr
      | some d4 =>
      cases hd5 : evalDih2D sb jS j2sq jy5 jx5 jx0 jx4 jx2 jx3 jx1 (sigBit lf.sig 5) with
      | none => simp only [jS, j2sq, jy0, jy1, jy2, jy3, jy4, jy5, jx0, jx1, jx2, jx3, jx4, jx5] at hd0 hd1 hd2 hd3 hd4 hd5; simp [hd0, hd1, hd2, hd3, hd4, hd5] at hr
      | some d5 =>
        have hd0' := hd0; have hd1' := hd1; have hd2' := hd2
        have hd3' := hd3; have hd4' := hd4; have hd5' := hd5
        simp only [jS, j2sq, jy0, jy1, jy2, jy3, jy4, jy5, jx0, jx1, jx2, jx3, jx4, jx5] at hd0 hd1 hd2 hd3 hd4 hd5
        simp only [hd0, hd1, hd2, hd3, hd4, hd5, Option.some.injEq] at hr
        subst hr
        have hd0E := evalDih2D_sound hval (sigBit lf.sig 0) hSE h2sqE hy0E hx0E hx1E hx2E hx3E hx4E hx5E hd0'
        have hd1E := evalDih2D_sound hval (sigBit lf.sig 1) hSE h2sqE hy1E hx1E hx2E hx0E hx4E hx5E hx3E hd1'
        have hd2E := evalDih2D_sound hval (sigBit lf.sig 2) hSE h2sqE hy2E hx2E hx0E hx1E hx5E hx3E hx4E hd2'
        have hd3E := evalDih2D_sound hval (sigBit lf.sig 3) hSE h2sqE hy3E hx3E hx2E hx4E hx0E hx5E hx1E hd3'
        have hd4E := evalDih2D_sound hval (sigBit lf.sig 4) hSE h2sqE hy4E hx4E hx0E hx5E hx1E hx3E hx2E hd4'
        have hd5E := evalDih2D_sound hval (sigBit lf.sig 5) hSE h2sqE hy5E hx5E hx0E hx4E hx2E hx3E hx1E hd5'
        have hw0E : S2Encl b (fun x =>
            (if !cfg.lm0 then (4 * mm1 / Real.pi) * negGR + (qrVal cfg.cB : ℝ)
             else (x 0 * gchi1R + gchi0R) * negGR + (qrVal cfg.cB : ℝ)))
            (if !cfg.lm0 then .const (siAdd (siMul56 si4Mm1Pi (if cfg.gHalf then siNegHalf56 else siNegOne56)) (siPackQR56 cfg.cB))
             else s2AddC (s2MulK (s2AddC (s2MulK jy0 siGchi1) siGchi0) (if cfg.gHalf then siNegHalf56 else siNegOne56)) (siPackQR56 cfg.cB)) := by
          cases cfg.lm0
          · simp only [Bool.not_false, ↓reduceIte]
            exact s2_const _ (V2Sound.siMem_add (V2Sound.siMem_mul56 siMem_si4Mm1Pi hnegG) (siMem_packQRVal cfg.cB))
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact s2_addC hval (s2_mulK hval (s2_addC hval (s2_mulK hval hy0E siMem_siGchi1) siMem_siGchi0) hnegG) (siMem_packQRVal cfg.cB)
        have hw3E : S2Encl b (fun x =>
            (if !cfg.lm3 then (4 * mm1 / Real.pi) * negGR
             else (x 1 * gchi1R + gchi0R) * negGR))
            (if !cfg.lm3 then .const (siMul56 si4Mm1Pi (if cfg.gHalf then siNegHalf56 else siNegOne56))
             else s2MulK (s2AddC (s2MulK jy3 siGchi1) siGchi0) (if cfg.gHalf then siNegHalf56 else siNegOne56)) := by
          cases cfg.lm3
          · simp only [Bool.not_false, ↓reduceIte]
            exact s2_const _ (V2Sound.siMem_mul56 siMem_si4Mm1Pi hnegG)
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact s2_mulK hval (s2_addC hval (s2_mulK hval hy3E siMem_siGchi1) siMem_siGchi0) hnegG
        have hw1m := V2Sound.siMem_mul56 (V2Sound.siMem_add (V2Sound.siMem_mul56 hy1m siMem_siGchi1) siMem_siGchi0) hnegG
        have hw2m := V2Sound.siMem_mul56 (V2Sound.siMem_add (V2Sound.siMem_mul56 hy2m siMem_siGchi1) siMem_siGchi0) hnegG
        have hw4m := V2Sound.siMem_mul56 (V2Sound.siMem_add (V2Sound.siMem_mul56 hy4m siMem_siGchi1) siMem_siGchi0) hnegG
        have hw5m := V2Sound.siMem_mul56 (V2Sound.siMem_add (V2Sound.siMem_mul56 hy5m siMem_siGchi1) siMem_siGchi0) hnegG
        have hacc0 := s2_addC hval (s2_mulK hval hsqE hcVol) (V2Sound.siMem_mul56 siMem_si8Mm1 hcG)
        have hacc1 := s2_add hval hacc0 (s2_mul hval hd0E hw0E)
        have hacc2 := s2_add hval hacc1 (s2_mulK hval hd1E hw1m)
        have hacc3 := s2_add hval hacc2 (s2_mulK hval hd2E hw2m)
        have hacc4 := s2_add hval hacc3 (s2_mul hval hd3E hw3E)
        have hacc5 := s2_add hval hacc4 (s2_mulK hval hd4E hw4m)
        have hacc6 := s2_add hval hacc5 (s2_mulK hval hd5E hw5m)
        have hpolyE := evalPoly2DS2_sound hval cfg.poly hy0E hy3E
        have htotE := s2_sub hval hacc6 hpolyE
        have hpos := s2SlackOk_pos hval htotE hok
        -- Identify the evaluated real expression with `oxGenFCfg - evalPoly2D` on `x ∈ b ⊆ root`
        intro x hx
        have hpx := hpos x hx
        have hrx := hsub_mem x hx
        have hy_mem := embedY_mem_box6 (cfg := cfg) hrx
        have hlm_all := hroot.lm_ok (embedY cfg x) hy_mem
        have hd0_eq := dih_formula_eq cfg root hroot 0 (by decide) (sigBit lf.sig 0) x hrx
        have hd1_eq := dih_formula_eq cfg root hroot 1 (by decide) (sigBit lf.sig 1) x hrx
        have hd2_eq := dih_formula_eq cfg root hroot 2 (by decide) (sigBit lf.sig 2) x hrx
        have hd3_eq := dih_formula_eq cfg root hroot 3 (by decide) (sigBit lf.sig 3) x hrx
        have hd4_eq := dih_formula_eq cfg root hroot 4 (by decide) (sigBit lf.sig 4) x hrx
        have hd5_eq := dih_formula_eq cfg root hroot 5 (by decide) (sigBit lf.sig 5) x hrx
        dsimp only [dihPerm] at hd0_eq hd1_eq hd2_eq hd3_eq hd4_eq hd5_eq
        simp only [Nat.reduceLT, ↓reduceDIte] at hd0_eq hd1_eq hd2_eq hd3_eq hd4_eq hd5_eq
        dsimp only [w2R, w3R, w5R, w6R] at hpx
        simp only [embedY, vec6] at hd0_eq hd1_eq hd2_eq hd3_eq hd4_eq hd5_eq hpx
        rw [hd0_eq, hd1_eq, hd2_eq, hd3_eq, hd4_eq, hd5_eq] at hpx
        have hlm0 := lm_weight_eq cfg.gHalf cfg.lm0 (x 0)
          (fun h => by have := hlm_all 0; simp [cornerOxCfg, embedY, vec6, h] at this; exact this)
          (fun h => by have := hlm_all 0; simp [cornerOxCfg, embedY, vec6, h] at this; exact this)
        have hlm1 := lm_weight_eq cfg.gHalf true w2R
          (fun _ => by have := hlm_all 1; simp [cornerOxCfg, embedY, vec6] at this; exact this)
          (fun h => by cases h)
        have hlm2 := lm_weight_eq cfg.gHalf true w3R
          (fun _ => by have := hlm_all 2; simp [cornerOxCfg, embedY, vec6] at this; exact this)
          (fun h => by cases h)
        have hlm3 := lm_weight_eq cfg.gHalf cfg.lm3 (x 1)
          (fun h => by have := hlm_all 3; simp [cornerOxCfg, embedY, vec6, h] at this; exact this)
          (fun h => by have := hlm_all 3; simp [cornerOxCfg, embedY, vec6, h] at this; exact this)
        have hlm4 := lm_weight_eq cfg.gHalf true w5R
          (fun _ => by have := hlm_all 4; simp [cornerOxCfg, embedY, vec6] at this; exact this)
          (fun h => by cases h)
        have hlm5 := lm_weight_eq cfg.gHalf true w6R
          (fun _ => by have := hlm_all 5; simp [cornerOxCfg, embedY, vec6] at this; exact this)
          (fun h => by cases h)
        -- Unfold oxGenFCfg and close cleanly in milliseconds!
        have hox_eq : oxGenFCfg (cornerOxCfg cfg) (embedY cfg x) - evalPoly2D cfg.poly (x 0) (x 1) =
            Real.sqrt (deltaXY (embedY cfg x)) * cVolR + 8 * mm1 * gR +
            dihYPerm 0 (embedY cfg x) * (if !cfg.lm0 then 4 * mm1 / Real.pi * negGR + (qrVal cfg.cB : ℝ)
              else (x 0 * gchi1R + gchi0R) * negGR + (qrVal cfg.cB : ℝ)) +
            dihYPerm 1 (embedY cfg x) * ((w2R * gchi1R + gchi0R) * negGR) +
            dihYPerm 2 (embedY cfg x) * ((w3R * gchi1R + gchi0R) * negGR) +
            dihYPerm 3 (embedY cfg x) * (if !cfg.lm3 then 4 * mm1 / Real.pi * negGR
              else (x 1 * gchi1R + gchi0R) * negGR) +
            dihYPerm 4 (embedY cfg x) * ((w5R * gchi1R + gchi0R) * negGR) +
            dihYPerm 5 (embedY cfg x) * ((w6R * gchi1R + gchi0R) * negGR) -
            evalPoly2D cfg.poly (x 0) (x 1) := by
          have hd0c : (qrVal dZero : ℝ) = 0 := by
            rw [qrVal_eq_div]; dsimp [dZero]; norm_num
          have hlm0' : (if !cfg.lm0 then 4 * mm1 / Real.pi * negGR + (qrVal cfg.cB : ℝ)
              else (x 0 * gchi1R + gchi0R) * negGR + (qrVal cfg.cB : ℝ)) =
              -(if cfg.gHalf then (1 / 2 : ℝ) else 1) * (4 * mm1 / Real.pi - 8 * mm2 / Real.pi * lmfun (x 0 / 2)) + (qrVal cfg.cB : ℝ) := by
            cases h0 : cfg.lm0 <;> simp only [h0, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlm0 ⊢ <;> linarith only [hlm0]
          simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hlm1 hlm2 hlm4 hlm5
          rw [hlm0', hlm1, hlm2, hlm3, hlm4, hlm5]
          unfold oxGenFCfg cornerOxCfg oxGenF gamma4fgcy volY volXf dihYPerm
          rw [vol4f_eq]
          simp only [embedY, vec6, deltaXY, hd0c, dZero, sq,
            Int.cast_zero, Nat.cast_zero, zero_add, zero_div, Rat.cast_zero,
            Bool.false_eq_true, ↓reduceIte]
          set sD := Real.sqrt (deltaX (x 0 * x 0) (↑(qrVal cfg.w2) * ↑(qrVal cfg.w2)) (↑(qrVal cfg.w3) * ↑(qrVal cfg.w3))
            (x 1 * x 1) (↑(qrVal cfg.w5) * ↑(qrVal cfg.w5)) (↑(qrVal cfg.w6) * ↑(qrVal cfg.w6)))
          set a0 := dihY (x 0) (↑(qrVal cfg.w2)) (↑(qrVal cfg.w3)) (x 1) (↑(qrVal cfg.w5)) (↑(qrVal cfg.w6))
          set a1 := dihY (↑(qrVal cfg.w2)) (↑(qrVal cfg.w3)) (x 0) (↑(qrVal cfg.w5)) (↑(qrVal cfg.w6)) (x 1)
          set a2 := dihY (↑(qrVal cfg.w3)) (x 0) (↑(qrVal cfg.w2)) (↑(qrVal cfg.w6)) (x 1) (↑(qrVal cfg.w5))
          set a3 := dihY (x 1) (↑(qrVal cfg.w3)) (↑(qrVal cfg.w5)) (x 0) (↑(qrVal cfg.w6)) (↑(qrVal cfg.w2))
          set a4 := dihY (↑(qrVal cfg.w5)) (x 0) (↑(qrVal cfg.w6)) (↑(qrVal cfg.w2)) (x 1) (↑(qrVal cfg.w3))
          set a5 := dihY (↑(qrVal cfg.w6)) (x 0) (↑(qrVal cfg.w5)) (↑(qrVal cfg.w3)) (x 1) (↑(qrVal cfg.w2))
          set l0 := lmfun (x 0 / 2); set l1 := lmfun (↑(qrVal cfg.w2) / 2); set l2 := lmfun (↑(qrVal cfg.w3) / 2)
          set l3 := lmfun (x 1 / 2); set l4 := lmfun (↑(qrVal cfg.w5) / 2); set l5 := lmfun (↑(qrVal cfg.w6) / 2)
          set p := evalPoly2D cfg.poly (x 0) (x 1)
          simp only [qrVal_eq_div]
          push_cast
          cases hg : cfg.gHalf <;> simp only [cVolR, gR, hg, Bool.false_eq_true, ↓reduceIte] <;> ring
        dsimp only [w2R, w3R, w5R, w6R, embedY, vec6] at hox_eq
        change evalPoly2D cfg.poly (x 0) (x 1) < oxGenFCfg (cornerOxCfg cfg) (vec6 (x 0) (qrVal cfg.w2 : ℝ) (qrVal cfg.w3 : ℝ) (x 1) (qrVal cfg.w5 : ℝ) (qrVal cfg.w6 : ℝ))
        linarith only [hpx, hox_eq]

/-- **MASTER ONE-SHOT 2D CORNER POLYNOMIAL THEOREM (`FlatCoreV2` Direct `SJet2`)**:
Exact drop-in replacement for `oxCorner2D_gt_poly` using `checkLeaf2DBatchFlat56`. -/
theorem oxCorner2D_gt_poly_flat56 (cfg : Poly2DCfg) (root : CBox2)
    (batches : List (List Leaf2D)) (tree : Tree2D)
    (hrootB : checkCornerRoot2DB cfg root = true)
    (hbatches : ∀ b ∈ batches, checkLeaf2DBatchFlat56 cfg root b = true)
    (htree : checkTree2D ((batches.flatten.map leaf2DBox).toArray) root tree = true) :
    ∀ y1 y4 : ℝ,
      (qrVal (root.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrVal (root.hi 0) : ℝ) →
      (qrVal (root.lo 1) : ℝ) ≤ y4 → y4 ≤ (qrVal (root.hi 1) : ℝ) →
      evalPoly2D cfg.poly y1 y4 <
        oxGenFCfg (cornerOxCfg cfg)
          (vec6 y1 (qrVal cfg.w2 : ℝ) (qrVal cfg.w3 : ℝ) y4 (qrVal cfg.w5 : ℝ) (qrVal cfg.w6 : ℝ)) := by
  have hroot := oxRootCond_of_checkCornerRoot2DB cfg root hrootB
  have hcert : ∀ idx (h : idx < ((batches.flatten.map leaf2DBox).toArray).size),
      ∀ x, box2Mem (((batches.flatten.map leaf2DBox).toArray)[idx]) x →
        evalPoly2D cfg.poly (x 0) (x 1) < oxGenFCfg (cornerOxCfg cfg) (embedY cfg x) := by
    intro idx hlt x hx
    have hmem : ((batches.flatten.map leaf2DBox).toArray)[idx] ∈ batches.flatten.map leaf2DBox := by
      simp
    obtain ⟨lf, hlf_flat, hbox_eq⟩ := List.mem_map.mp hmem
    obtain ⟨b, hb_mem, hlf_b⟩ := List.mem_flatten.mp hlf_flat
    rw [← hbox_eq] at hx
    exact checkLeaf2DFlat56_sound hroot (List.all_eq_true.mp (hbatches b hb_mem) lf hlf_b) x hx
  intro y1 y4 h1l h1h h4l h4h
  have hx : box2Mem root (vec2 y1 y4) := by
    intro i; fin_cases i
    · exact ⟨h1l, h1h⟩
    · exact ⟨h4l, h4h⟩
  exact checkTree2D_sound _ _ hcert tree root htree (vec2 y1 y4) hx

end Kepler.Nli.OxCompact.Masters
