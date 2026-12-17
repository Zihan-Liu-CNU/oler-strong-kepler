/-
Kepler.Nli.T11Direct.CloseA2c — lane `t11-direct-20-close-w1` (2026-12-10).

Closes Batch A2c (the 2 Wave P1b deferred `taudD1numX` debts):
  - `mainEstimate_1347067436_proved` (9 leaves, zero-Mathlib sharded `BernBoxCore`)
  - `mainEstimate_6877738680_proved` (26 leaves, zero-Mathlib sharded `BernBoxCore`)

All heavy `by decide` leaf checks live in zero-Mathlib shards (`CertTaud134S*`,
`CertTaud687S*`) at < 4.5 GB RSS; this bridge module performs ZERO `by decide`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.T11Direct.BernBoxSound
public import Kepler.Nli.Certs.T11Direct.CertTaud134All
public import Kepler.Nli.Certs.T11Direct.CertTaud687All
public import Kepler.Text.Local.Scs.MainEstimate

public import Kepler.Text.Local.Scs.AppendixConcl


@[expose] public section

set_option autoImplicit false

namespace Kepler.Nli.T11Direct.CloseA2c

open Kepler.Text
open Kepler.Nli.Engines.BernPoly (evalListPoly evalListUB)
open Kepler.Nli.Engines.BernPoly.Subbox (sol0_gt_5512 sol0_lt_5513)
open Kepler.Nli.T11Direct.BernBoxCore
open Kepler.Nli.T11Direct.BernBoxSound

/-! ## 0. Soundness of `BernBoxCore.checkBoxTreeFast4` -/

private noncomputable def dotIntR : List Int → List ℝ → ℝ
  | [], _ => 0
  | _, [] => 0
  | c :: cs, v :: vs => (c : ℝ) * v + dotIntR cs vs

private noncomputable def dotRR : List ℝ → List ℝ → ℝ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotRR as bs

private theorem evalListUB_pos_fast {α : Type} (ev : α → ℝ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (u : List α) (hne : u ≠ []) (hall : ∀ a ∈ u, 0 < ev a) :
    0 < evalListUB ev s u := by
  induction u with
  | nil => exact absurd rfl hne
  | cons a us ih =>
    cases us with
    | nil =>
      simp only [evalListUB, List.length_nil, pow_zero, mul_one, mul_zero, add_zero]
      exact hall a (List.mem_cons_self ..)
    | cons b bs =>
      have ha : 0 < ev a := hall a (List.mem_cons_self ..)
      have hrec : 0 < evalListUB ev s (b :: bs) :=
        ih (List.cons_ne_nil _ _) (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      rw [evalListUB]
      rcases eq_or_lt_of_le hs0 with rfl | hs0'
      · simp [ha]
      · have h1 : 0 ≤ ev a * (1 - s) ^ (b :: bs).length :=
          mul_nonneg ha.le (pow_nonneg (by linarith) _)
        have h2 : 0 < s * evalListUB ev s (b :: bs) := mul_pos hs0' hrec
        linarith

private theorem mulLin1D_go_len (a b prev : Int) (ys : List Int) :
    (mulLin1D.go a b prev ys).length = ys.length + 1 := by
  induction ys generalizing prev with
  | nil => rfl
  | cons y ys ih => simp [mulLin1D.go, ih]

private theorem mulLin1D_len (a b : Int) (u : List Int) (hne : u ≠ []) :
    (mulLin1D a b u).length = u.length + 1 := by
  cases u with
  | nil => exact absurd rfl hne
  | cons x xs => simp [mulLin1D, mulLin1D_go_len]

private theorem evalListUB_mulLin1D_go (a b : Int) (s : ℝ) (prev : Int) (ys : List Int) :
    evalListUB (fun c : Int => (c : ℝ)) s (mulLin1D.go a b prev ys) =
      (b : ℝ) * (prev : ℝ) * (1 - s) ^ ys.length +
      ((a : ℝ) * (1 - s) + (b : ℝ) * s) * evalListUB (fun c : Int => (c : ℝ)) s ys := by
  induction ys generalizing prev with
  | nil => simp [mulLin1D.go, evalListUB]
  | cons y ys ih =>
    simp only [mulLin1D.go, evalListUB, mulLin1D_go_len, ih, List.length_cons, pow_succ]
    push_cast; ring

private theorem evalListUB_mulLin1D (a b : Int) (s : ℝ) (u : List Int) :
    evalListUB (fun c : Int => (c : ℝ)) s (mulLin1D a b u) =
      ((a : ℝ) * (1 - s) + (b : ℝ) * s) * evalListUB (fun c : Int => (c : ℝ)) s u := by
  cases u with
  | nil => simp [mulLin1D, evalListUB]
  | cons x xs =>
    simp only [mulLin1D, evalListUB, mulLin1D_go_len, evalListUB_mulLin1D_go, pow_succ]
    push_cast; ring

private theorem powLin_len (a b : Int) (n : Nat) (acc : List Int) (hne : acc ≠ []) :
    (powLin a b n acc).length = acc.length + n := by
  induction n generalizing acc with
  | zero => simp [powLin]
  | succ n ih =>
    have hne' : mulLin1D a b acc ≠ [] := by
      intro h; have := mulLin1D_len a b acc hne; rw [h] at this; simp at this
    rw [powLin, ih _ hne', mulLin1D_len a b acc hne]; omega

private theorem evalListUB_powLin (a b : Int) (n : Nat) (s : ℝ) (acc : List Int) :
    evalListUB (fun c : Int => (c : ℝ)) s (powLin a b n acc) =
      ((a : ℝ) * (1 - s) + (b : ℝ) * s) ^ n * evalListUB (fun c : Int => (c : ℝ)) s acc := by
  induction n generalizing acc with
  | zero => simp [powLin]
  | succ n ih =>
    rw [powLin, ih, evalListUB_mulLin1D, pow_succ']; ring

private theorem bernBasisRow_len (a m d k : Nat) (hk : k ≤ d) :
    (bernBasisRow a m d k).length = d + 1 := by
  unfold bernBasisRow
  have hne1 : powLin (a : Int) ((a + 1 : Nat) : Int) k [(m ^ (d - k) : Int)] ≠ [] := by
    intro h
    have := powLin_len (a : Int) ((a + 1 : Nat) : Int) k [(m ^ (d - k) : Int)] (List.cons_ne_nil _ _)
    rw [h] at this; simp at this; omega
  rw [powLin_len 1 1 (d - k) _ hne1, powLin_len _ _ k _ (List.cons_ne_nil _ _)]
  simp only [List.length_singleton]; omega

private theorem evalListUB_bernBasisRow (a m d k : Nat) (s : ℝ) :
    evalListUB (fun c : Int => (c : ℝ)) s (bernBasisRow a m d k) =
      (m : ℝ) ^ (d - k) * ((a : ℝ) + s) ^ k := by
  unfold bernBasisRow
  rw [evalListUB_powLin, evalListUB_powLin]
  simp only [evalListUB, List.length_nil, pow_zero, mul_one, mul_zero, add_zero]
  have h1 : ((1 : Int) : ℝ) * (1 - s) + ((1 : Int) : ℝ) * s = 1 := by push_cast; ring
  have h2 : ((a : Int) : ℝ) * (1 - s) + (((a + 1 : Nat) : Int) : ℝ) * s = (a : ℝ) + s := by
    push_cast; ring
  rw [h1, one_pow, one_mul, h2]; push_cast; ring

private theorem transposeMat_len (n : Nat) (rows : List (List Int)) :
    (transposeMat n rows).length = n := by
  induction n generalizing rows with
  | zero => rfl
  | succ n ih => simp [transposeMat, ih]

private theorem dotIntR_heads_tails (s : ℝ) (n : Nat) (rows : List (List Int))
    (hlen : ∀ r ∈ rows, r.length = n + 1) (vs : List ℝ) :
    dotIntR (rows.map fun r => match r with | h :: _ => h | [] => 0) vs * (1 - s) ^ n +
      s * dotRR ((rows.map fun r => match r with | _ :: t => t | [] => []).map
          (evalListUB (fun c : Int => (c : ℝ)) s)) vs =
      dotRR (rows.map (evalListUB (fun c : Int => (c : ℝ)) s)) vs := by
  induction rows generalizing vs with
  | nil => simp [dotIntR, dotRR]
  | cons r rs ih =>
    have hr := hlen r (List.mem_cons_self ..)
    cases r with
    | nil => simp at hr
    | cons h t =>
      simp only [List.length_cons, Nat.succ.injEq] at hr
      cases vs with
      | nil => simp [dotIntR, dotRR]
      | cons v vs' =>
        simp only [List.map_cons, dotIntR, dotRR, evalListUB, hr]
        have hrec := ih (fun x hx => hlen x (List.mem_cons_of_mem _ hx)) vs'
        linarith

private theorem dotRR_nil_right (as : List ℝ) : dotRR as [] = 0 := by
  cases as <;> rfl

private theorem evalListUB_transposeMat (s : ℝ) (n : Nat) (rows : List (List Int))
    (hlen : ∀ r ∈ rows, r.length = n) (vs : List ℝ) :
    evalListUB (fun col => dotIntR col vs) s (transposeMat n rows) =
      dotRR (rows.map (evalListUB (fun c : Int => (c : ℝ)) s)) vs := by
  induction n generalizing rows with
  | zero =>
    simp only [transposeMat, evalListUB]
    induction rows generalizing vs with
    | nil => simp [dotRR]
    | cons r rs ih =>
      have hr : r = [] := List.eq_nil_of_length_eq_zero (hlen r (List.mem_cons_self ..))
      cases vs with
      | nil => simp [dotRR]
      | cons v vs' =>
        simp only [List.map_cons, hr, evalListUB, dotRR, zero_mul, zero_add]
        exact ih vs' (fun x hx => hlen x (List.mem_cons_of_mem _ hx))
  | succ n ih =>
    simp only [transposeMat, evalListUB, transposeMat_len]
    have htl : ∀ r ∈ rows.map (fun r => match r with | _ :: t => t | [] => []), r.length = n := by
      intro r hr
      rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
      have := hlen r0 hr0
      cases r0 with
      | nil => simp at this
      | cons _ t => simpa using this
    have hih := ih (rows.map fun r => match r with | _ :: t => t | [] => []) htl
    exact (congrArg (fun v => dotIntR (rows.map fun r => match r with | h :: _ => h | [] => 0) vs * (1 - s) ^ n + s * v) hih).trans
      (dotIntR_heads_tails s n rows hlen vs)

private theorem dotRR_powers_eq (a m : ℝ) (hm : m ≠ 0) (s : ℝ) (d : Nat) (k0 : Nat) (vs : List ℝ)
    (hle : k0 + vs.length ≤ d + 1) :
    dotRR (((List.range' k0 (d + 1 - k0)).map fun k => m ^ (d - k) * (a + s) ^ k)) vs =
      m ^ (d - k0) * (a + s) ^ k0 * evalListPoly id ((a + s) / m) vs := by
  induction vs generalizing k0 with
  | nil => simp [dotRR_nil_right, evalListPoly]
  | cons v vs' ih =>
    have hlt : k0 < d + 1 := by simp at hle; omega
    have hsub : d + 1 - k0 = (d + 1 - (k0 + 1)) + 1 := by omega
    rw [hsub, List.range'_succ, List.map_cons, dotRR, evalListPoly]
    have hrec := ih (k0 + 1) (by simp at hle ⊢; omega)
    rw [hrec]
    cases vs' with
    | nil => simp [evalListPoly]
    | cons v1 vs1 =>
      have hdk : d - k0 = (d - (k0 + 1)) + 1 := by simp at hle; omega
      have hp1 : m ^ (d - k0) = m ^ (d - (k0 + 1)) * m := by rw [hdk, pow_succ]
      have hp2 : (a + s) ^ (k0 + 1) = (a + s) ^ k0 * (a + s) := pow_succ (a + s) k0
      rw [hp1, hp2]
      simp only [id_eq]
      field_simp [hm]

private theorem evalListUB_bernMatT (a m d : Nat) (hm : 0 < m) (s : ℝ) (vs : List ℝ)
    (hlen : vs.length ≤ d + 1) :
    evalListUB (fun col => dotIntR col vs) s (bernMatT a m d) =
      (m : ℝ) ^ d * evalListPoly id (((a : ℝ) + s) / (m : ℝ)) vs := by
  unfold bernMatT
  have hrowlen : ∀ r ∈ (List.range (d + 1)).map (bernBasisRow a m d), r.length = d + 1 := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    exact bernBasisRow_len a m d k (by omega)
  rw [evalListUB_transposeMat s (d + 1) _ hrowlen vs, List.map_map]
  have hfn : (evalListUB (fun c : Int => (c : ℝ)) s ∘ bernBasisRow a m d) =
      (fun k => (m : ℝ) ^ (d - k) * ((a : ℝ) + s) ^ k) := by
    funext k; exact evalListUB_bernBasisRow a m d k s
  rw [hfn, List.range_eq_range']
  have h := dotRR_powers_eq (a : ℝ) (m : ℝ) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)) s d 0 vs (by omega)
  simpa using h

private theorem dotGo_eq_dotIntR (acc : Int) (cs bs : List Int) :
    (dotGo acc cs bs : ℝ) = (acc : ℝ) + dotIntR cs (bs.map fun b : Int => (b : ℝ)) := by
  induction cs generalizing acc bs with
  | nil => simp [dotGo, dotIntR]
  | cons c cs ih =>
    cases bs with
    | nil => simp [dotGo, dotIntR]
    | cons b bs =>
      simp only [dotGo, List.map_cons, dotIntR]
      split_ifs with hc
      · have hc0 : c = 0 := beq_iff_eq.mp hc
        subst hc0; rw [ih]; simp
      · rw [ih]; push_cast; ring

private theorem evalPoly_sc1 (c : Int) (p : Poly 1) (x : Fin 1 → ℝ) :
    evalPoly (n := 1) (sc1 c p) x = (c : ℝ) * evalPoly (n := 1) p x := by
  induction p with
  | nil => simp [sc1, evalPoly, evalListPoly]
  | cons a as ih => simp only [sc1, evalPoly, evalListPoly] at ih ⊢; push_cast; rw [ih]; ring

private theorem evalPoly_addSc1 (c : Int) (p q : Poly 1) (x : Fin 1 → ℝ) :
    evalPoly (n := 1) (addSc1 c p q) x = evalPoly (n := 1) q x + (c : ℝ) * evalPoly (n := 1) p x := by
  induction p generalizing q with
  | nil => simp [addSc1, evalPoly, evalListPoly]
  | cons a as ih =>
    cases q with
    | nil =>
      change evalPoly (n := 1) (sc1 c (a :: as)) x = 0 + (c : ℝ) * evalPoly (n := 1) (a :: as) x
      rw [evalPoly_sc1, zero_add]
    | cons b bs =>
      simp only [addSc1, evalPoly, evalListPoly] at ih ⊢; push_cast; rw [ih]; ring

private theorem evalPoly_sc2 (c : Int) (p : Poly 2) (x : Fin 2 → ℝ) :
    evalPoly (n := 2) (sc2 c p) x = (c : ℝ) * evalPoly (n := 2) p x := by
  induction p with
  | nil => simp [sc2, evalPoly, evalListPoly]
  | cons a as ih =>
    change evalPoly (n := 1) (sc1 c a) (fun i => x i.succ) + x 0 * evalPoly (n := 2) (sc2 c as) x =
      (c : ℝ) * (evalPoly (n := 1) a (fun i => x i.succ) + x 0 * evalPoly (n := 2) as x)
    rw [evalPoly_sc1, ih]; ring

private theorem evalPoly_addSc2 (c : Int) (p q : Poly 2) (x : Fin 2 → ℝ) :
    evalPoly (n := 2) (addSc2 c p q) x = evalPoly (n := 2) q x + (c : ℝ) * evalPoly (n := 2) p x := by
  induction p generalizing q with
  | nil => simp [addSc2, evalPoly, evalListPoly]
  | cons a as ih =>
    cases q with
    | nil =>
      change evalPoly (n := 2) (sc2 c (a :: as)) x = 0 + (c : ℝ) * evalPoly (n := 2) (a :: as) x
      rw [evalPoly_sc2, zero_add]
    | cons b bs =>
      change evalPoly (n := 1) (addSc1 c a b) (fun i => x i.succ) + x 0 * evalPoly (n := 2) (addSc2 c as bs) x =
        (evalPoly (n := 1) b (fun i => x i.succ) + x 0 * evalPoly (n := 2) bs x) +
        (c : ℝ) * (evalPoly (n := 1) a (fun i => x i.succ) + x 0 * evalPoly (n := 2) as x)
      rw [evalPoly_addSc1, ih]; ring

private theorem evalPoly_sc3 (c : Int) (p : Poly 3) (x : Fin 3 → ℝ) :
    evalPoly (n := 3) (sc3 c p) x = (c : ℝ) * evalPoly (n := 3) p x := by
  induction p with
  | nil => simp [sc3, evalPoly, evalListPoly]
  | cons a as ih =>
    change evalPoly (n := 2) (sc2 c a) (fun i => x i.succ) + x 0 * evalPoly (n := 3) (sc3 c as) x =
      (c : ℝ) * (evalPoly (n := 2) a (fun i => x i.succ) + x 0 * evalPoly (n := 3) as x)
    rw [evalPoly_sc2, ih]; ring

private theorem evalPoly_addSc3 (c : Int) (p q : Poly 3) (x : Fin 3 → ℝ) :
    evalPoly (n := 3) (addSc3 c p q) x = evalPoly (n := 3) q x + (c : ℝ) * evalPoly (n := 3) p x := by
  induction p generalizing q with
  | nil => simp [addSc3, evalPoly, evalListPoly]
  | cons a as ih =>
    cases q with
    | nil =>
      change evalPoly (n := 3) (sc3 c (a :: as)) x = 0 + (c : ℝ) * evalPoly (n := 3) (a :: as) x
      rw [evalPoly_sc3, zero_add]
    | cons b bs =>
      change evalPoly (n := 2) (addSc2 c a b) (fun i => x i.succ) + x 0 * evalPoly (n := 3) (addSc3 c as bs) x =
        (evalPoly (n := 2) b (fun i => x i.succ) + x 0 * evalPoly (n := 3) bs x) +
        (c : ℝ) * (evalPoly (n := 2) a (fun i => x i.succ) + x 0 * evalPoly (n := 3) as x)
      rw [evalPoly_addSc2, ih]; ring

private theorem evalPoly_lc1 (acc : Poly 1) (cs : List Int) (ps : List (Poly 1)) (x : Fin 1 → ℝ) :
    evalPoly (n := 1) (lc1 acc cs ps) x =
      evalPoly (n := 1) acc x + dotIntR cs (ps.map fun p => evalPoly (n := 1) p x) := by
  induction cs generalizing acc ps with
  | nil => simp [lc1, dotIntR]
  | cons c cs ih =>
    cases ps with
    | nil => simp [lc1, dotIntR]
    | cons p ps =>
      simp only [lc1, List.map_cons, dotIntR]
      split_ifs with hc
      · have hc0 : c = 0 := beq_iff_eq.mp hc; subst hc0; rw [ih]; simp
      · rw [ih, evalPoly_addSc1]; ring

private theorem evalPoly_lc2 (acc : Poly 2) (cs : List Int) (ps : List (Poly 2)) (x : Fin 2 → ℝ) :
    evalPoly (n := 2) (lc2 acc cs ps) x =
      evalPoly (n := 2) acc x + dotIntR cs (ps.map fun p => evalPoly (n := 2) p x) := by
  induction cs generalizing acc ps with
  | nil => simp [lc2, dotIntR]
  | cons c cs ih =>
    cases ps with
    | nil => simp [lc2, dotIntR]
    | cons p ps =>
      simp only [lc2, List.map_cons, dotIntR]
      split_ifs with hc
      · have hc0 : c = 0 := beq_iff_eq.mp hc; subst hc0; rw [ih]; simp
      · rw [ih, evalPoly_addSc2]; ring

private theorem evalPoly_lc3 (acc : Poly 3) (cs : List Int) (ps : List (Poly 3)) (x : Fin 3 → ℝ) :
    evalPoly (n := 3) (lc3 acc cs ps) x =
      evalPoly (n := 3) acc x + dotIntR cs (ps.map fun p => evalPoly (n := 3) p x) := by
  induction cs generalizing acc ps with
  | nil => simp [lc3, dotIntR]
  | cons c cs ih =>
    cases ps with
    | nil => simp [lc3, dotIntR]
    | cons p ps =>
      simp only [lc3, List.map_cons, dotIntR]
      split_ifs with hc
      · have hc0 : c = 0 := beq_iff_eq.mp hc; subst hc0; rw [ih]; simp
      · rw [ih, evalPoly_addSc3]; ring

private theorem sc1_len (c : Int) (p : List Int) : (sc1 c p).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => simp [sc1, ih]

private theorem addSc1_len_le (c : Int) (p q : List Int) (d : Nat) (hp : p.length ≤ d) (hq : q.length ≤ d) :
    (addSc1 c p q).length ≤ d := by
  induction p generalizing q d with
  | nil => simpa [addSc1] using hq
  | cons a as ih =>
    cases q with
    | nil => simp only [addSc1, sc1_len]; exact hp
    | cons b bs =>
      cases d with
      | zero => simp at hp
      | succ d => simp only [addSc1, List.length_cons] at hp hq ⊢; exact Nat.succ_le_succ (ih bs d (by omega) (by omega))

private theorem lc1_deg_le (acc : Poly 1) (cs : List Int) (ps : List (Poly 1)) (d3 : Nat)
    (hacc : acc.length ≤ d3 + 1) (hps : ∀ p ∈ ps, p.length ≤ d3 + 1) :
    (lc1 acc cs ps).length ≤ d3 + 1 := by
  induction cs generalizing acc ps with
  | nil => simpa [lc1] using hacc
  | cons c cs ih =>
    cases ps with
    | nil => simpa [lc1] using hacc
    | cons p ps =>
      simp only [lc1]
      split_ifs
      · exact ih acc ps hacc (fun q hq => hps q (List.mem_cons_of_mem _ hq))
      · exact ih (addSc1 c p acc) ps
          (addSc1_len_le c p acc (d3 + 1) (hps p (List.mem_cons_self ..)) hacc)
          (fun q hq => hps q (List.mem_cons_of_mem _ hq))

private theorem sc2_len (c : Int) (p : Poly 2) : (sc2 c p).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => simp [sc2, ih]

private theorem sc2_deg_le (c : Int) (p : Poly 2) (d2 d3 : Nat)
    (h : p.length ≤ d2 + 1 ∧ ∀ q ∈ p, q.length ≤ d3 + 1) :
    (sc2 c p).length ≤ d2 + 1 ∧ ∀ q ∈ sc2 c p, q.length ≤ d3 + 1 := by
  induction p with
  | nil => simp [sc2]
  | cons a as ih =>
    have hrec := ih ⟨by have := h.1; simp at this; omega, fun q hq => h.2 q (List.mem_cons_of_mem _ hq)⟩
    refine ⟨by rw [sc2_len]; exact h.1, fun q hq => ?_⟩
    simp only [sc2, List.mem_cons] at hq
    rcases hq with rfl | hq
    · rw [sc1_len]; exact h.2 a (List.mem_cons_self ..)
    · exact hrec.2 q hq

private theorem addSc2_deg_le (c : Int) (p q : Poly 2) (d2 d3 : Nat)
    (hp : p.length ≤ d2 + 1 ∧ ∀ r ∈ p, r.length ≤ d3 + 1)
    (hq : q.length ≤ d2 + 1 ∧ ∀ r ∈ q, r.length ≤ d3 + 1) :
    (addSc2 c p q).length ≤ d2 + 1 ∧ ∀ r ∈ addSc2 c p q, r.length ≤ d3 + 1 := by
  induction p generalizing q d2 with
  | nil => simpa [addSc2] using hq
  | cons a as ih =>
    cases q with
    | nil => exact sc2_deg_le c (a :: as) d2 d3 hp
    | cons b bs =>
      cases d2 with
      | zero =>
        have has : as = [] := List.eq_nil_of_length_eq_zero (by have := hp.1; simp only [List.length_cons] at this; omega)
        have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by have := hq.1; simp only [List.length_cons] at this; omega)
        subst has; subst hbs
        refine ⟨by simp [addSc2], fun r hr => ?_⟩
        simp only [addSc2, List.mem_singleton] at hr; subst hr
        exact addSc1_len_le c a b (d3 + 1) (hp.2 a (List.mem_cons_self ..)) (hq.2 b (List.mem_cons_self ..))
      | succ d2 =>
        have hrec := ih bs d2 ⟨by have := hp.1; simp only [List.length_cons] at this; omega, fun r hr => hp.2 r (List.mem_cons_of_mem _ hr)⟩
          ⟨by have := hq.1; simp only [List.length_cons] at this; omega, fun r hr => hq.2 r (List.mem_cons_of_mem _ hr)⟩
        refine ⟨by simp only [addSc2, List.length_cons]; omega, fun r hr => ?_⟩
        simp only [addSc2, List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact addSc1_len_le c a b (d3 + 1) (hp.2 a (List.mem_cons_self ..)) (hq.2 b (List.mem_cons_self ..))
        · exact hrec.2 r hr

private theorem lc2_deg_le (acc : Poly 2) (cs : List Int) (ps : List (Poly 2)) (d2 d3 : Nat)
    (hacc : acc.length ≤ d2 + 1 ∧ ∀ r ∈ acc, r.length ≤ d3 + 1)
    (hps : ∀ p ∈ ps, p.length ≤ d2 + 1 ∧ ∀ r ∈ p, r.length ≤ d3 + 1) :
    (lc2 acc cs ps).length ≤ d2 + 1 ∧ ∀ r ∈ lc2 acc cs ps, r.length ≤ d3 + 1 := by
  induction cs generalizing acc ps with
  | nil => simpa [lc2] using hacc
  | cons c cs ih =>
    cases ps with
    | nil => simpa [lc2] using hacc
    | cons p ps =>
      simp only [lc2]
      split_ifs
      · exact ih acc ps hacc (fun q hq => hps q (List.mem_cons_of_mem _ hq))
      · exact ih (addSc2 c p acc) ps (addSc2_deg_le c p acc d2 d3 (hps p (List.mem_cons_self ..)) hacc)
          (fun q hq => hps q (List.mem_cons_of_mem _ hq))

private theorem sc3_len (c : Int) (p : Poly 3) : (sc3 c p).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => simp [sc3, ih]

private theorem sc3_deg_le (c : Int) (p : Poly 3) (d1 d2 d3 : Nat)
    (h : p.length ≤ d1 + 1 ∧ ∀ q ∈ p, q.length ≤ d2 + 1 ∧ ∀ r ∈ q, r.length ≤ d3 + 1) :
    (sc3 c p).length ≤ d1 + 1 ∧ ∀ q ∈ sc3 c p, q.length ≤ d2 + 1 ∧ ∀ r ∈ q, r.length ≤ d3 + 1 := by
  induction p with
  | nil => simp [sc3]
  | cons a as ih =>
    have hrec := ih ⟨by have := h.1; simp at this; omega, fun q hq => h.2 q (List.mem_cons_of_mem _ hq)⟩
    refine ⟨by rw [sc3_len]; exact h.1, fun q hq => ?_⟩
    simp only [sc3, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact sc2_deg_le c a d2 d3 (h.2 a (List.mem_cons_self ..))
    · exact hrec.2 q hq

private theorem addSc3_deg_le (c : Int) (p q : Poly 3) (d1 d2 d3 : Nat)
    (hp : p.length ≤ d1 + 1 ∧ ∀ s ∈ p, s.length ≤ d2 + 1 ∧ ∀ r ∈ s, r.length ≤ d3 + 1)
    (hq : q.length ≤ d1 + 1 ∧ ∀ s ∈ q, s.length ≤ d2 + 1 ∧ ∀ r ∈ s, r.length ≤ d3 + 1) :
    (addSc3 c p q).length ≤ d1 + 1 ∧ ∀ s ∈ addSc3 c p q, s.length ≤ d2 + 1 ∧ ∀ r ∈ s, r.length ≤ d3 + 1 := by
  induction p generalizing q d1 with
  | nil => simpa [addSc3] using hq
  | cons a as ih =>
    cases q with
    | nil => exact sc3_deg_le c (a :: as) d1 d2 d3 hp
    | cons b bs =>
      cases d1 with
      | zero =>
        have has : as = [] := List.eq_nil_of_length_eq_zero (by have := hp.1; simp only [List.length_cons] at this; omega)
        have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by have := hq.1; simp only [List.length_cons] at this; omega)
        subst has; subst hbs
        refine ⟨by simp [addSc3], fun s hs => ?_⟩
        simp only [addSc3, List.mem_singleton] at hs; subst hs
        exact addSc2_deg_le c a b d2 d3 (hp.2 a (List.mem_cons_self ..)) (hq.2 b (List.mem_cons_self ..))
      | succ d1 =>
        have hrec := ih bs d1 ⟨by have := hp.1; simp only [List.length_cons] at this; omega, fun s hs => hp.2 s (List.mem_cons_of_mem _ hs)⟩
          ⟨by have := hq.1; simp only [List.length_cons] at this; omega, fun s hs => hq.2 s (List.mem_cons_of_mem _ hs)⟩
        refine ⟨by simp only [addSc3, List.length_cons]; omega, fun s hs => ?_⟩
        simp only [addSc3, List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact addSc2_deg_le c a b d2 d3 (hp.2 a (List.mem_cons_self ..)) (hq.2 b (List.mem_cons_self ..))
        · exact hrec.2 s hs

private theorem lc3_deg_le (acc : Poly 3) (cs : List Int) (ps : List (Poly 3)) (d1 d2 d3 : Nat)
    (hacc : acc.length ≤ d1 + 1 ∧ ∀ s ∈ acc, s.length ≤ d2 + 1 ∧ ∀ r ∈ s, r.length ≤ d3 + 1)
    (hps : ∀ p ∈ ps, p.length ≤ d1 + 1 ∧ ∀ s ∈ p, s.length ≤ d2 + 1 ∧ ∀ r ∈ s, r.length ≤ d3 + 1) :
    (lc3 acc cs ps).length ≤ d1 + 1 ∧ ∀ s ∈ lc3 acc cs ps, s.length ≤ d2 + 1 ∧ ∀ r ∈ s, r.length ≤ d3 + 1 := by
  induction cs generalizing acc ps with
  | nil => simpa [lc3] using hacc
  | cons c cs ih =>
    cases ps with
    | nil => simpa [lc3] using hacc
    | cons p ps =>
      simp only [lc3]
      split_ifs
      · exact ih acc ps hacc (fun q hq => hps q (List.mem_cons_of_mem _ hq))
      · exact ih (addSc3 c p acc) ps (addSc3_deg_le c p acc d1 d2 d3 (hps p (List.mem_cons_self ..)) hacc)
          (fun q hq => hps q (List.mem_cons_of_mem _ hq))

private theorem evalListPoly_map_id {α : Type} (ev : α → ℝ) (t : ℝ) (ps : List α) :
    evalListPoly id t (ps.map ev) = evalListPoly ev t ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [evalListPoly, ih]

private theorem check4Spec_sound (a0 m0 d0 a1 m1 d1 a2 m2 d2 a3 m3 d3 : Nat)
    (hm0 : 0 < m0) (hm1 : 0 < m1) (hm2 : 0 < m2) (hm3 : 0 < m3) (p : Poly 4)
    (hdeg : pDegsOK (fin4 d0 d1 d2 d3) p = true)
    (hchk : check4Spec a0 m0 d0 a1 m1 d1 a2 m2 d2 a3 m3 d3 p = true)
    (s : Fin 4 → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) :
    0 < evalPoly p (fin4 (((a0 : ℝ) + s 0) / (m0 : ℝ)) (((a1 : ℝ) + s 1) / (m1 : ℝ))
        (((a2 : ℝ) + s 2) / (m2 : ℝ)) (((a3 : ℝ) + s 3) / (m3 : ℝ))) := by
  -- Extract degree bounds from `pDegsOK`
  simp only [pDegsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hdeg
  have hlen0 : p.length ≤ d0 + 1 := by have h0 := hdeg.1; dsimp only [fin4] at h0; omega
  have hdeg3 : ∀ p3 ∈ p, p3.length ≤ d1 + 1 ∧
      ∀ p2 ∈ p3, p2.length ≤ d2 + 1 ∧ ∀ p1 ∈ p2, p1.length ≤ d3 + 1 := fun p3 hp3 => by
    have h3 := hdeg.2 p3 hp3
    have h3a := h3.1; dsimp only [fin4, Fin.succ] at h3a
    refine ⟨by omega, fun p2 hp2 => ?_⟩
    have h2 := h3.2 p2 hp2
    have h2a := h2.1; dsimp only [fin4, Fin.succ] at h2a
    refine ⟨by omega, fun p1 hp1 => ?_⟩
    have h1 := h2.2 p1 hp1
    have h1a := h1.1; dsimp only [fin4, Fin.succ] at h1a
    omega
  set t0 : ℝ := ((a0 : ℝ) + s 0) / (m0 : ℝ)
  set t1 : ℝ := ((a1 : ℝ) + s 1) / (m1 : ℝ)
  set t2 : ℝ := ((a2 : ℝ) + s 2) / (m2 : ℝ)
  set t3 : ℝ := ((a3 : ℝ) + s 3) / (m3 : ℝ)
  set x4 : Fin 4 → ℝ := fin4 t0 t1 t2 t3
  set x3 : Fin 3 → ℝ := fun i => x4 i.succ
  set x2 : Fin 2 → ℝ := fun i => x3 i.succ
  set x1 : Fin 1 → ℝ := fun i => x2 i.succ
  have hx1 : x1 0 = t3 := rfl
  have hx2 : x2 0 = t2 := rfl
  have hx3 : x3 0 = t1 := rfl
  have hx4 : x4 0 = t0 := rfl
  have hne_mt : ∀ a m d, bernMatT a m d ≠ [] := fun a m d h => by
    have := transposeMat_len (d + 1) ((List.range (d + 1)).map (bernBasisRow a m d))
    unfold bernMatT at h; rw [h] at this; simp at this
  simp only [check4Spec, List.all_eq_true, decide_eq_true_eq] at hchk
  have hs3_pos : ∀ c0 ∈ bernMatT a0 m0 d0, 0 < evalPoly (n := 3) (lc3 [] c0 p) x3 := by
    intro c0 hc0
    have hdeg_s3 := lc3_deg_le [] c0 p d1 d2 d3 ⟨by simp, by simp⟩ hdeg3
    have hs2_pos : ∀ c1 ∈ bernMatT a1 m1 d1, 0 < evalPoly (n := 2) (lc2 [] c1 (lc3 [] c0 p)) x2 := by
      intro c1 hc1
      have hdeg_s2 := lc2_deg_le [] c1 (lc3 [] c0 p) d2 d3 ⟨by simp, by simp⟩ hdeg_s3.2
      have hs1_pos : ∀ c2 ∈ bernMatT a2 m2 d2, 0 < evalPoly (n := 1) (lc1 [] c2 (lc2 [] c1 (lc3 [] c0 p))) x1 := by
        intro c2 hc2
        set s1 := lc1 [] c2 (lc2 [] c1 (lc3 [] c0 p))
        have hdeg_s1 := lc1_deg_le [] c2 (lc2 [] c1 (lc3 [] c0 p)) d3 (by simp) hdeg_s2.2
        have hall3 : ∀ c3 ∈ bernMatT a3 m3 d3, 0 < dotIntR c3 (s1.map fun b : Int => (b : ℝ)) := by
          intro c3 hc3
          have hpos : (0 : ℝ) < (dotGo 0 c3 s1 : ℝ) := Int.cast_pos.mpr (hchk c0 hc0 c1 hc1 c2 hc2 c3 hc3)
          rw [dotGo_eq_dotIntR] at hpos; simpa using hpos
        have hub3 := evalListUB_pos_fast (fun col => dotIntR col (s1.map fun b : Int => (b : ℝ)))
          (s 3) (hs 3).1 (hs 3).2 (bernMatT a3 m3 d3) (hne_mt a3 m3 d3) hall3
        rw [evalListUB_bernMatT a3 m3 d3 hm3 (s 3) _ (by simpa using hdeg_s1), evalListPoly_map_id] at hub3
        have hm3p : (0 : ℝ) < (m3 : ℝ) ^ d3 := pow_pos (Nat.cast_pos.mpr hm3) d3
        have hres : 0 < evalListPoly (fun c : Int => (c : ℝ)) t3 s1 := pos_of_mul_pos_right hub3 hm3p.le
        simpa [evalPoly, hx1] using hres
      have hall2 : ∀ c2 ∈ bernMatT a2 m2 d2,
          0 < dotIntR c2 ((lc2 [] c1 (lc3 [] c0 p)).map fun q => evalPoly (n := 1) q x1) := by
        intro c2 hc2
        have h := hs1_pos c2 hc2
        rw [evalPoly_lc1] at h; simpa [evalPoly, evalListPoly] using h
      have hub2 := evalListUB_pos_fast _ (s 2) (hs 2).1 (hs 2).2 (bernMatT a2 m2 d2) (hne_mt a2 m2 d2) hall2
      rw [evalListUB_bernMatT a2 m2 d2 hm2 (s 2) _ (by simpa using hdeg_s2.1), evalListPoly_map_id] at hub2
      have hm2p : (0 : ℝ) < (m2 : ℝ) ^ d2 := pow_pos (Nat.cast_pos.mpr hm2) d2
      have hres : 0 < evalListPoly (fun q => evalPoly (n := 1) q x1) t2 (lc2 [] c1 (lc3 [] c0 p)) :=
        pos_of_mul_pos_right hub2 hm2p.le
      simpa [evalPoly, hx2, x1] using hres
    have hall1 : ∀ c1 ∈ bernMatT a1 m1 d1,
        0 < dotIntR c1 ((lc3 [] c0 p).map fun q => evalPoly (n := 2) q x2) := by
      intro c1 hc1
      have h := hs2_pos c1 hc1
      rw [evalPoly_lc2] at h; simpa [evalPoly, evalListPoly] using h
    have hub1 := evalListUB_pos_fast _ (s 1) (hs 1).1 (hs 1).2 (bernMatT a1 m1 d1) (hne_mt a1 m1 d1) hall1
    rw [evalListUB_bernMatT a1 m1 d1 hm1 (s 1) _ (by simpa using hdeg_s3.1), evalListPoly_map_id] at hub1
    have hm1p : (0 : ℝ) < (m1 : ℝ) ^ d1 := pow_pos (Nat.cast_pos.mpr hm1) d1
    have hres : 0 < evalListPoly (fun q => evalPoly (n := 2) q x2) t1 (lc3 [] c0 p) :=
      pos_of_mul_pos_right hub1 hm1p.le
    simpa [evalPoly, hx3, x2] using hres
  have hall0 : ∀ c0 ∈ bernMatT a0 m0 d0, 0 < dotIntR c0 (p.map fun q => evalPoly (n := 3) q x3) := by
    intro c0 hc0
    have h := hs3_pos c0 hc0
    rw [evalPoly_lc3] at h; simpa [evalPoly, evalListPoly] using h
  have hub0 := evalListUB_pos_fast _ (s 0) (hs 0).1 (hs 0).2 (bernMatT a0 m0 d0) (hne_mt a0 m0 d0) hall0
  rw [evalListUB_bernMatT a0 m0 d0 hm0 (s 0) _ (by simpa using hlen0), evalListPoly_map_id] at hub0
  have hm0p : (0 : ℝ) < (m0 : ℝ) ^ d0 := pow_pos (Nat.cast_pos.mpr hm0) d0
  have hres : 0 < evalListPoly (fun q => evalPoly (n := 3) q x3) t0 p :=
    pos_of_mul_pos_right hub0 hm0p.le
  simpa [evalPoly, hx4, x3] using hres

private theorem evalPoly_pScale {n : Nat} (k : Nat) (p : Poly n) (x : Fin n → ℝ) :
    evalPoly (pScale k p) x = (k : ℝ) * evalPoly p x := by
  induction n with
  | zero => simp [pScale, evalPoly]
  | succ m ih =>
    change evalListPoly (fun q => evalPoly q (fun i => x i.succ)) (x 0) (p.map (pScale (n := m) k)) =
      (k : ℝ) * evalListPoly (fun q => evalPoly q (fun i => x i.succ)) (x 0) p
    induction p with
    | nil => simp [evalListPoly]
    | cons a as iha => simp only [List.map_cons, evalListPoly, ih, iha]; ring

private theorem exists_pos_of_pComb4_pos (ps : List (Poly 4)) (ws : List (Nat × Nat))
    (t : Fin 4 → ℝ) (hpos : 0 < evalPoly (pComb4 ps ws) t) :
    ∃ p ∈ ps, 0 < evalPoly p t := by
  induction ws with
  | nil => simp [pComb4, c_evalPoly_zero] at hpos
  | cons kw rest ih =>
    rcases kw with ⟨idx, w⟩
    simp only [pComb4] at hpos
    cases hget : ps[idx]? with
    | none => rw [hget] at hpos; exact ih hpos
    | some p =>
      rw [hget, c_evalPoly_add] at hpos
      have hmem : p ∈ ps := List.mem_of_getElem? hget
      by_cases hp : 0 < evalPoly p t
      · exact ⟨p, hmem, hp⟩
      · have hle : evalPoly p t ≤ 0 := le_of_not_gt hp
        have hterm : evalPoly (if w == 1 then p else pScale w p) t ≤ 0 := by
          split_ifs
          · exact hle
          · rw [evalPoly_pScale]; exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg w) hle
        exact ih (by linarith)

private theorem checkBoxTreeFast4_sound_aux (ps : List (Poly 4)) (degs : List (Fin 4 → Nat))
    (tree : BernTree 4) (box : Fin 4 → Nat × Nat)
    (hchk : checkBoxTreeFast4 ps degs box tree = true)
    (t : Fin 4 → ℝ) (ht : ∀ i : Fin 4, ((box i).1 : ℝ) / ((box i).2 : ℝ) ≤ t i ∧
        t i ≤ (((box i).1 : ℝ) + 1) / ((box i).2 : ℝ))
    (hm : ∀ i : Fin 4, 0 < (box i).2) :
    ∃ p ∈ ps, 0 < evalPoly p t := by
  induction tree generalizing box with
  | leaf ws =>
    simp only [checkBoxTreeFast4, checkLeafFast4, Bool.and_eq_true, decide_eq_true_eq] at hchk
    let s : Fin 4 → ℝ := fun i => ((box i).2 : ℝ) * t i - ((box i).1 : ℝ)
    have hs : ∀ i : Fin 4, 0 ≤ s i ∧ s i ≤ 1 := fun i => by
      have hmi : (0 : ℝ) < ((box i).2 : ℝ) := Nat.cast_pos.mpr (hm i)
      have hti := ht i
      have h1 : ((box i).1 : ℝ) ≤ t i * ((box i).2 : ℝ) := (div_le_iff₀ hmi).mp hti.1
      have h2 : t i * ((box i).2 : ℝ) ≤ ((box i).1 : ℝ) + 1 := (le_div_iff₀ hmi).mp hti.2
      exact ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
    have hpos := check4Spec_sound (box 0).1 (box 0).2 _ (box 1).1 (box 1).2 _
      (box 2).1 (box 2).2 _ (box 3).1 (box 3).2 _
      (hm 0) (hm 1) (hm 2) (hm 3) (pComb4 ps ws) hchk.1.2 hchk.2 s hs
    have hteq : fin4 (((box 0).1 + s 0) / (box 0).2) (((box 1).1 + s 1) / (box 1).2)
        (((box 2).1 + s 2) / (box 2).2) (((box 3).1 + s 3) / (box 3).2) = t := by
      have hcoord : ∀ i : Fin 4, (((box i).1 : ℝ) + s i) / ((box i).2 : ℝ) = t i := fun i => by
        have hmi : ((box i).2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hm i))
        dsimp only [s]; field_simp [hmi]; ring
      funext i; fin_cases i
      · exact hcoord 0
      · exact hcoord 1
      · exact hcoord 2
      · exact hcoord 3
    rw [hteq] at hpos
    exact exists_pos_of_pComb4_pos ps ws t hpos
  | split axis l r ihl ihr =>
    simp only [checkBoxTreeFast4, Bool.and_eq_true] at hchk
    set a := (box axis).1; set m := (box axis).2
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (hm axis)
    by_cases hmid : t axis ≤ (2 * (a : ℝ) + 1) / (2 * (m : ℝ))
    · refine ihl (boxLeft box axis) hchk.1 (fun i => ?_) (fun i => ?_)
      · by_cases hi : i = axis
        · subst hi; simp only [boxLeft, boxUpd, ↓reduceIte]; push_cast
          have hlo := (ht i).1
          constructor
          · have : (2 * (a : ℝ)) / (2 * (m : ℝ)) = (a : ℝ) / (m : ℝ) := by field_simp [ne_of_gt hm_pos]
            rw [this]; exact hlo
          · exact hmid
        · simp only [boxLeft, boxUpd, hi, ↓reduceIte]; exact ht i
      · by_cases hi : i = axis
        · subst hi; simp only [boxLeft, boxUpd, ↓reduceIte]; have := hm i; omega
        · simp only [boxLeft, boxUpd, hi, ↓reduceIte]; exact hm i
    · refine ihr (boxRight box axis) hchk.2 (fun i => ?_) (fun i => ?_)
      · by_cases hi : i = axis
        · subst hi; simp only [boxRight, boxUpd, ↓reduceIte]; push_cast
          have hhi := (ht i).2
          constructor
          · exact le_of_not_ge hmid
          · have : (2 * (a : ℝ) + 1 + 1) / (2 * (m : ℝ)) = ((a : ℝ) + 1) / (m : ℝ) := by
              field_simp [ne_of_gt hm_pos]; ring
            rw [this]; exact hhi
        · simp only [boxRight, boxUpd, hi, ↓reduceIte]; exact ht i
      · by_cases hi : i = axis
        · subst hi; simp only [boxRight, boxUpd, ↓reduceIte]; have := hm i; omega
        · simp only [boxRight, boxUpd, hi, ↓reduceIte]; exact hm i

private theorem checkBoxTreeFast4_sound (ps : List (Poly 4)) (degs : List (Fin 4 → Nat))
    (tree : BernTree 4) (hchk : checkBoxTreeFast4 ps degs (unitBox 4) tree = true)
    (t : Fin 4 → ℝ) (ht : ∀ i : Fin 4, 0 ≤ t i ∧ t i ≤ 1) :
    ∃ p ∈ ps, 0 < evalPoly p t :=
  checkBoxTreeFast4_sound_aux ps degs tree (unitBox 4) hchk t
    (fun i => by simp only [unitBox]; norm_num; exact ht i)
    (fun _ => by simp [unitBox])

private theorem deltaX_scale (c x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX (c * x1) (c * x2) (c * x3) (c * x4) (c * x5) (c * x6) =
      c ^ 3 * deltaX x1 x2 x3 x4 x5 x6 := by
  unfold deltaX; ring

private theorem deltaX1_t11_scale (c x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX1_t11 (c * x1) (c * x2) (c * x3) (c * x4) (c * x5) (c * x6) =
      c ^ 2 * deltaX1_t11 x1 x2 x3 x4 x5 x6 := by
  unfold deltaX1_t11; ring

/-! ## 1. `mainEstimate_1347067436_proved` (9 leaves) -/

section Taud134
open Kepler.Nli.T11Direct.Taud134Polys
open Kepler.Nli.T11Direct.CertTaud134All

private structure EvalCtx134 (y1 y2 y3 y4 : ℝ) (t : Fin 4 → ℝ) : Prop where
  hy1 : evalPoly pY1 t = 1000 * y1
  hy2 : evalPoly pY2 t = 1000 * y2
  hy3 : evalPoly pY3 t = 1000 * y3
  hx4 : evalPoly pX4 t = 1000000 * (y4 * y4)

private theorem mkCtx134 (y1 y2 y3 y4 : ℝ) :
    EvalCtx134 y1 y2 y3 y4
      ![(1000 * y1 - 2000) / 520, (1000 * y2 - 2000) / 520,
        (1000 * y3 - 2000) / 520, (1000000 * (y4 * y4) - 9060100) / 1418069] := by
  constructor <;>
    (simp only [pY1, pY2, pY3, pX4, c_evalPoly_pLin, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; push_cast; ring)

private theorem eval134_pD {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (h : EvalCtx134 y1 y2 y3 y4 t) :
    evalPoly pD_lit t = (1000000 : ℝ) ^ 3 * deltaY y1 y2 y3 y4 2 2 := by
  rw [← pD_lit_eq, c_evalPoly_trim]
  have hc4 : evalPoly pC4 t = 1000000 * ((2 : ℝ) * 2) := by rw [pC4, c_evalPoly_const]; norm_num
  have hs1 : evalPoly (pSq pY1) t = 1000000 * (y1 * y1) := by rw [c_evalPoly_pSq, h.hy1]; ring
  have hs2 : evalPoly (pSq pY2) t = 1000000 * (y2 * y2) := by rw [c_evalPoly_pSq, h.hy2]; ring
  have hs3 : evalPoly (pSq pY3) t = 1000000 * (y3 * y3) := by rw [c_evalPoly_pSq, h.hy3]; ring
  unfold pD; rw [c_evalPoly_pDeltaX, hs1, hs2, hs3, h.hx4, hc4, deltaX_scale]; rfl

private theorem eval134_pD1 {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (h : EvalCtx134 y1 y2 y3 y4 t) :
    evalPoly pD1_lit t = (1000000 : ℝ) ^ 2 * yOfX deltaX1_t11 y1 y2 y3 y4 2 2 := by
  rw [← pD1_lit_eq, c_evalPoly_trim]
  have hc4 : evalPoly pC4 t = 1000000 * ((2 : ℝ) * 2) := by rw [pC4, c_evalPoly_const]; norm_num
  have hs1 : evalPoly (pSq pY1) t = 1000000 * (y1 * y1) := by rw [c_evalPoly_pSq, h.hy1]; ring
  have hs2 : evalPoly (pSq pY2) t = 1000000 * (y2 * y2) := by rw [c_evalPoly_pSq, h.hy2]; ring
  have hs3 : evalPoly (pSq pY3) t = 1000000 * (y3 * y3) := by rw [c_evalPoly_pSq, h.hy3]; ring
  unfold pD1; rw [c_evalPoly_pDeltaX1, hs1, hs2, hs3, h.hx4, hc4]
  have heq := deltaX1_t11_scale 1000000 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (2 * 2) (2 * 2)
  unfold yOfX deltaX1_t11 at heq ⊢
  linarith

private theorem eval134_pDP {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (h : EvalCtx134 y1 y2 y3 y4 t) :
    evalPoly pDP_lit t = (1000 : ℝ) ^ 5 * (yOfX deltaX1_t11 y1 y2 y3 y4 2 2 * 2 * y1) := by
  rw [← pDP_lit_eq, c_evalPoly_trim]; unfold pDP
  rw [c_evalPoly_mul, c_evalPoly_const, c_evalPoly_mul, eval134_pD1 h, h.hy1]
  push_cast; ring

private theorem eval134_pDPP {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (h : EvalCtx134 y1 y2 y3 y4 t) :
    evalPoly pDPP_lit t = (1000 : ℝ) ^ 4 * ((-8 : ℝ) * (y1 * y1) * (y4 * y4) +
      yOfX deltaX1_t11 y1 y2 y3 y4 2 2 * 2) := by
  rw [← pDPP_lit_eq, c_evalPoly_trim]; unfold pDPP
  have hs1 : evalPoly (pSq pY1) t = 1000000 * (y1 * y1) := by rw [c_evalPoly_pSq, h.hy1]; ring
  rw [c_evalPoly_add, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_mul, hs1, h.hx4,
    c_evalPoly_mul, c_evalPoly_const, eval134_pD1 h]
  push_cast; ring

private theorem eval134_pMU {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (h : EvalCtx134 y1 y2 y3 y4 t) :
    evalPoly pMU t = (100000 : ℝ) * muY_t11 y1 y2 y3 := by
  unfold pMU
  rw [c_evalPoly_sub, c_evalPoly_sub, c_evalPoly_sub, c_evalPoly_const, c_evalPoly_mul,
    c_evalPoly_const, h.hy1, h.hy2, h.hy3]
  unfold muY_t11; push_cast; ring

private theorem eval134_pNegTD2 {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (hy1 : 0 ≤ y1)
    (hy2 : 0 ≤ y2) (hy3 : 0 ≤ y3) (h : EvalCtx134 y1 y2 y3 y4 t) :
    evalPoly pNegTD2_lit t = -(400 : ℝ) * (1000 : ℝ) ^ 11 * yOfX taudD2numX_t11 y1 y2 y3 y4 2 2 := by
  rw [← pNegTD2_lit_eq, c_evalPoly_trim]; unfold pNegTD2
  have hD := eval134_pD h; have hDP := eval134_pDP h
  have hDPP := eval134_pDPP h; have hMU := eval134_pMU h
  have hsq1 : Real.sqrt (y1 * y1) = y1 := Real.sqrt_mul_self hy1
  have hsq2 : Real.sqrt (y2 * y2) = y2 := Real.sqrt_mul_self hy2
  have hsq3 : Real.sqrt (y3 * y3) = y3 := Real.sqrt_mul_self hy3
  rw [c_evalPoly_sub, c_evalPoly_add, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_mul,
    c_evalPoly_mul, c_evalPoly_pSq, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_mul,
    c_evalPoly_mul, hD, hDP, hDPP, hMU]
  unfold yOfX taudD2numX_t11 mu6X_t11 deltaY
  rw [hsq1, hsq2, hsq3]; push_cast; ring

theorem mainEstimate_1347067436_proved : mainEstimate_1347067436 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hy5 : y5 = 2 := le_antisymm h5h h5l
  have hy6 : y6 = 2 := le_antisymm h6h h6l
  subst hy5; subst hy6
  have hx4 : (9.0601 : ℝ) ≤ y4 * y4 ∧ y4 * y4 ≤ 10.478169 := ⟨by nlinarith, by nlinarith⟩
  let t : Fin 4 → ℝ :=
    ![(1000 * y1 - 2000) / 520, (1000 * y2 - 2000) / 520,
      (1000 * y3 - 2000) / 520, (1000000 * (y4 * y4) - 9060100) / 1418069]
  have ht : ∀ i : Fin 4, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i <;> dsimp [t] <;> constructor <;>
      linarith [h1l, h1h, h2l, h2h, h3l, h3h, hx4.1, hx4.2]
  have hctx : EvalCtx134 y1 y2 y3 y4 t := mkCtx134 y1 y2 y3 y4
  obtain ⟨p, hp, hpos⟩ := checkBoxTreeFast4_sound ps134 degs134 tree134 p134_box_ok t ht
  simp only [ps134, List.mem_cons, List.not_mem_nil, or_false] at hp
  have hsq1 : Real.sqrt (y1 * y1) = y1 := Real.sqrt_mul_self (by linarith)
  have hsq2 : Real.sqrt (y2 * y2) = y2 := Real.sqrt_mul_self (by linarith)
  have hsq3 : Real.sqrt (y3 * y3) = y3 := Real.sqrt_mul_self (by linarith)
  rcases hp with rfl | rfl | rfl
  · right; right; left
    rw [eval134_pNegTD2 (by linarith) (by linarith) (by linarith) hctx] at hpos
    linarith
  · right; right; right; left
    rw [← pTau134_lit_eq, c_evalPoly_trim] at hpos
    have hD := eval134_pD hctx; have hMU := eval134_pMU hctx
    have heval : evalPoly pTau134 t = ((52 : ℝ) * (10 : ℝ) ^ 14) ^ 2 *
        (muY_t11 y1 y2 y3 ^ 2 * deltaY y1 y2 y3 y4 2 2 -
          ((0.12 : ℝ) + (5513 : ℝ) / 5200 * (2.52 - y1)) ^ 2) := by
      unfold pTau134; dsimp only
      rw [c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_pSq, c_evalPoly_mul, c_evalPoly_const,
        c_evalPoly_pSq, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_add, c_evalPoly_const,
        c_evalPoly_mul, c_evalPoly_const, c_evalPoly_sub, c_evalPoly_const,
        hD, hMU, hctx.hy1]
      push_cast; ring
    rw [heval] at hpos
    have hdiff : 0 < muY_t11 y1 y2 y3 ^ 2 * deltaY y1 y2 y3 y4 2 2 -
        ((0.12 : ℝ) + (5513 : ℝ) / 5200 * (2.52 - y1)) ^ 2 := by linarith
    have hmu_pos : 0 < muY_t11 y1 y2 y3 := by unfold muY_t11; linarith
    have hrhs_pos : 0 < (0.12 : ℝ) + (5513 : ℝ) / 5200 * (2.52 - y1) := by linarith
    have hd_pos : 0 < deltaY y1 y2 y3 y4 2 2 := by
      have hsq : 0 < muY_t11 y1 y2 y3 ^ 2 * deltaY y1 y2 y3 y4 2 2 := by
        linarith [sq_nonneg ((0.12 : ℝ) + (5513 : ℝ) / 5200 * (2.52 - y1))]
      exact pos_of_mul_pos_right hsq (sq_nonneg _)
    have hsqrt_sq : (Real.sqrt (deltaY y1 y2 y3 y4 2 2) * muY_t11 y1 y2 y3) ^ 2 =
        muY_t11 y1 y2 y3 ^ 2 * deltaY y1 y2 y3 y4 2 2 := by
      rw [mul_pow, Real.sq_sqrt hd_pos.le]; ring
    have hsqrt_gt : (0.12 : ℝ) + (5513 : ℝ) / 5200 * (2.52 - y1) <
        Real.sqrt (deltaY y1 y2 y3 y4 2 2) * muY_t11 y1 y2 y3 := by
      have hlt : ((0.12 : ℝ) + (5513 : ℝ) / 5200 * (2.52 - y1)) ^ 2 <
          (Real.sqrt (deltaY y1 y2 y3 y4 2 2) * muY_t11 y1 y2 y3) ^ 2 := by linarith
      have hprod_nn : 0 ≤ Real.sqrt (deltaY y1 y2 y3 y4 2 2) * muY_t11 y1 y2 y3 := by positivity
      have habs := sq_lt_sq.mp hlt
      rw [abs_of_pos hrhs_pos, abs_of_nonneg hprod_nn] at habs
      exact habs
    have hsol_lt := sol0_lt_5513
    have h0v : h0 = (1.26 : ℝ) := rfl
    have hft : -((5513 : ℝ) / 5200 * (2.52 - y1)) ≤ flatTerm_t11 y1 := by
      unfold flatTerm_t11; rw [h0v]
      have hden : (2 : ℝ) * 1.26 - 2 = 52 / 100 := by norm_num
      have hnum : y1 - 2 * 1.26 = -(2.52 - y1) := by ring
      rw [hden, hnum]
      have hprod : sol0 * (2.52 - y1) ≤ (5513 : ℝ) / 10000 * (2.52 - y1) :=
        mul_le_mul_of_nonneg_right hsol_lt.le (by linarith)
      linarith
    unfold yOfX taudX_t11 flatTermX_t11; rw [hsq1, hsq2, hsq3]
    change (0.12 : ℝ) < flatTerm_t11 y1 + Real.sqrt (deltaY y1 y2 y3 y4 2 2) * muY_t11 y1 y2 y3
    linarith
  · left
    rw [← pD1Pos134_lit_eq, c_evalPoly_trim] at hpos
    have hD := eval134_pD hctx; have hDP := eval134_pDP hctx; have hMU := eval134_pMU hctx
    set d := deltaY y1 y2 y3 y4 2 2
    set A := (-0.07 : ℝ) * d + (1 / 2 : ℝ) * muY_t11 y1 y2 y3 *
        (yOfX deltaX1_t11 y1 y2 y3 y4 2 2 * 2 * y1)
    have hAeval : evalPoly pA134_lit t = (200 : ℝ) * (1000000 : ℝ) ^ 3 * A := by
      rw [← pA134_lit_eq, c_evalPoly_trim]; unfold pA134
      rw [c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_mul, c_evalPoly_const, hMU, hDP, hD]
      dsimp only [d, A]; push_cast; ring
    have heval : evalPoly pD1Pos134 t = ((200 : ℝ) * (1000000 : ℝ) ^ 3) ^ 2 *
        (((53 : ℝ) / 50) ^ 2 * d - A ^ 2) := by
      unfold pD1Pos134
      rw [c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_pSq, hD, hAeval]
      dsimp only [d]; push_cast; ring
    rw [heval] at hpos
    have hdiff : 0 < ((53 : ℝ) / 50) ^ 2 * d - A ^ 2 := by linarith
    have hd_pos : 0 < d := by linarith [sq_nonneg A]
    have hsqd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
    have hA_gt : -((53 : ℝ) / 50 * Real.sqrt d) < A := by
      have hsq : ((53 : ℝ) / 50 * Real.sqrt d) ^ 2 = ((53 : ℝ) / 50) ^ 2 * d := by
        rw [mul_pow, Real.sq_sqrt hd_pos.le]
      have hlt : A ^ 2 < ((53 : ℝ) / 50 * Real.sqrt d) ^ 2 := by linarith
      have hrhs_pos : 0 < (53 : ℝ) / 50 * Real.sqrt d := by positivity
      have habs := sq_lt_sq.mp hlt
      rw [abs_of_pos hrhs_pos] at habs
      exact (abs_lt.mp habs).1
    have hsol_gt := sol0_gt_5512
    have hc_lt : (53 : ℝ) / 50 < sol0 / 0.52 := by
      have h52 : (0.52 : ℝ) = 52 / 100 := by norm_num
      rw [h52]; linarith
    have hterm : (53 : ℝ) / 50 * Real.sqrt d < (sol0 / 0.52) * Real.sqrt d :=
      mul_lt_mul_of_pos_right hc_lt hsqd_pos
    unfold yOfX taudD1numX_t11 mu6X_t11; rw [hsq1, hsq2, hsq3]
    change (0 : ℝ) < A + (sol0 / 0.52) * Real.sqrt d
    linarith

end Taud134

/-! ## 2. `mainEstimate_6877738680_proved` (26 leaves) -/

section Taud687
open Kepler.Nli.T11Direct.Taud687Polys
open Kepler.Nli.T11Direct.CertTaud687All

private structure EvalCtx687 (y1 y2 y3 y4 : ℝ) (t : Fin 4 → ℝ) : Prop where
  hy1 : evalPoly pY1 t = 200 * y1
  hy2 : evalPoly pY2 t = 200 * y2
  hy3 : evalPoly pY3 t = 200 * y3
  hx4 : evalPoly pX4 t = 40000 * (y4 * y4)

private theorem mkCtx687 (y1 y2 y3 y4 : ℝ) :
    EvalCtx687 y1 y2 y3 y4
      ![(200 * y1 - 400) / 104, (200 * y2 - 400) / 104,
        (200 * y3 - 400) / 104, (40000 * (y4 * y4) - 362404) / 250685] := by
  constructor <;>
    (simp only [pY1, pY2, pY3, pX4, c_evalPoly_pLin, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; push_cast; ring)

private theorem eval687_pD {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (h : EvalCtx687 y1 y2 y3 y4 t) :
    evalPoly pD_lit t = (40000 : ℝ) ^ 3 * deltaY y1 y2 y3 y4 2 2 := by
  rw [← pD_lit_eq, c_evalPoly_trim]
  have hc4 : evalPoly pC4 t = 40000 * ((2 : ℝ) * 2) := by rw [pC4, c_evalPoly_const]; norm_num
  have hs1 : evalPoly (pSq pY1) t = 40000 * (y1 * y1) := by rw [c_evalPoly_pSq, h.hy1]; ring
  have hs2 : evalPoly (pSq pY2) t = 40000 * (y2 * y2) := by rw [c_evalPoly_pSq, h.hy2]; ring
  have hs3 : evalPoly (pSq pY3) t = 40000 * (y3 * y3) := by rw [c_evalPoly_pSq, h.hy3]; ring
  unfold pD; rw [c_evalPoly_pDeltaX, hs1, hs2, hs3, h.hx4, hc4, deltaX_scale]; rfl

private theorem eval687_pD1 {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (h : EvalCtx687 y1 y2 y3 y4 t) :
    evalPoly pD1_lit t = (40000 : ℝ) ^ 2 * yOfX deltaX1_t11 y1 y2 y3 y4 2 2 := by
  rw [← pD1_lit_eq, c_evalPoly_trim]
  have hc4 : evalPoly pC4 t = 40000 * ((2 : ℝ) * 2) := by rw [pC4, c_evalPoly_const]; norm_num
  have hs1 : evalPoly (pSq pY1) t = 40000 * (y1 * y1) := by rw [c_evalPoly_pSq, h.hy1]; ring
  have hs2 : evalPoly (pSq pY2) t = 40000 * (y2 * y2) := by rw [c_evalPoly_pSq, h.hy2]; ring
  have hs3 : evalPoly (pSq pY3) t = 40000 * (y3 * y3) := by rw [c_evalPoly_pSq, h.hy3]; ring
  unfold pD1; rw [c_evalPoly_pDeltaX1, hs1, hs2, hs3, h.hx4, hc4]
  have heq := deltaX1_t11_scale 40000 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (2 * 2) (2 * 2)
  unfold yOfX deltaX1_t11 at heq ⊢
  linarith

private theorem eval687_pDP {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (h : EvalCtx687 y1 y2 y3 y4 t) :
    evalPoly pDP_lit t = (200 : ℝ) ^ 5 * (yOfX deltaX1_t11 y1 y2 y3 y4 2 2 * 2 * y1) := by
  rw [← pDP_lit_eq, c_evalPoly_trim]; unfold pDP
  rw [c_evalPoly_mul, c_evalPoly_const, c_evalPoly_mul, eval687_pD1 h, h.hy1]
  push_cast; ring

private theorem eval687_pDPP {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (h : EvalCtx687 y1 y2 y3 y4 t) :
    evalPoly pDPP_lit t = (200 : ℝ) ^ 4 * ((-8 : ℝ) * (y1 * y1) * (y4 * y4) +
      yOfX deltaX1_t11 y1 y2 y3 y4 2 2 * 2) := by
  rw [← pDPP_lit_eq, c_evalPoly_trim]; unfold pDPP
  have hs1 : evalPoly (pSq pY1) t = 40000 * (y1 * y1) := by rw [c_evalPoly_pSq, h.hy1]; ring
  rw [c_evalPoly_add, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_mul, hs1, h.hx4,
    c_evalPoly_mul, c_evalPoly_const, eval687_pD1 h]
  push_cast; ring

private theorem eval687_pMU {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (h : EvalCtx687 y1 y2 y3 y4 t) :
    evalPoly pMU t = (20000 : ℝ) * muY_t11 y1 y2 y3 := by
  unfold pMU
  rw [c_evalPoly_sub, c_evalPoly_sub, c_evalPoly_sub, c_evalPoly_const, c_evalPoly_mul,
    c_evalPoly_const, h.hy1, h.hy2, h.hy3]
  unfold muY_t11; push_cast; ring

private theorem eval687_pNegTD2 {y1 y2 y3 y4 : ℝ} {t : Fin 4 → ℝ} (hy1 : 0 ≤ y1)
    (hy2 : 0 ≤ y2) (hy3 : 0 ≤ y3) (h : EvalCtx687 y1 y2 y3 y4 t) :
    evalPoly pNegTD2_lit t = -(400 : ℝ) * (200 : ℝ) ^ 11 * yOfX taudD2numX_t11 y1 y2 y3 y4 2 2 := by
  rw [← pNegTD2_lit_eq, c_evalPoly_trim]; unfold pNegTD2
  have hD := eval687_pD h; have hDP := eval687_pDP h
  have hDPP := eval687_pDPP h; have hMU := eval687_pMU h
  have hsq1 : Real.sqrt (y1 * y1) = y1 := Real.sqrt_mul_self hy1
  have hsq2 : Real.sqrt (y2 * y2) = y2 := Real.sqrt_mul_self hy2
  have hsq3 : Real.sqrt (y3 * y3) = y3 := Real.sqrt_mul_self hy3
  rw [c_evalPoly_sub, c_evalPoly_add, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_mul,
    c_evalPoly_mul, c_evalPoly_pSq, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_mul,
    c_evalPoly_mul, hD, hDP, hDPP, hMU]
  unfold yOfX taudD2numX_t11 mu6X_t11 deltaY
  rw [hsq1, hsq2, hsq3]; push_cast; ring

theorem mainEstimate_6877738680_proved : mainEstimate_6877738680 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hy5 : y5 = 2 := le_antisymm h5h h5l
  have hy6 : y6 = 2 := le_antisymm h6h h6l
  subst hy5; subst hy6
  have hx4 : (9.0601 : ℝ) ≤ y4 * y4 ∧ y4 * y4 ≤ 15.327225 := ⟨by nlinarith, by nlinarith⟩
  let t : Fin 4 → ℝ :=
    ![(200 * y1 - 400) / 104, (200 * y2 - 400) / 104,
      (200 * y3 - 400) / 104, (40000 * (y4 * y4) - 362404) / 250685]
  have ht : ∀ i : Fin 4, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i <;> dsimp [t] <;> constructor <;>
      linarith [h1l, h1h, h2l, h2h, h3l, h3h, hx4.1, hx4.2]
  have hctx : EvalCtx687 y1 y2 y3 y4 t := mkCtx687 y1 y2 y3 y4
  obtain ⟨p, hp, hpos⟩ := checkBoxTreeFast4_sound ps687 degs687 tree687 p687_box_ok t ht
  simp only [ps687, List.mem_cons, List.not_mem_nil, or_false] at hp
  have hsq1 : Real.sqrt (y1 * y1) = y1 := Real.sqrt_mul_self (by linarith)
  have hsq2 : Real.sqrt (y2 * y2) = y2 := Real.sqrt_mul_self (by linarith)
  have hsq3 : Real.sqrt (y3 * y3) = y3 := Real.sqrt_mul_self (by linarith)
  rcases hp with rfl | rfl | rfl | rfl
  · right; right; right; right
    rw [← pDLt15_lit_eq, c_evalPoly_trim, c_evalPoly_sub, c_evalPoly_const, eval687_pD hctx] at hpos
    push_cast at hpos; linarith
  · right; right; left
    rw [eval687_pNegTD2 (by linarith) (by linarith) (by linarith) hctx] at hpos
    linarith
  · right; right; right; left
    rw [← pTau687_lit_eq, c_evalPoly_trim] at hpos
    have hD := eval687_pD hctx; have hMU := eval687_pMU hctx
    have heval : evalPoly pTau687 t = ((13 : ℝ) * 16 * (10 : ℝ) ^ 10) ^ 2 *
        (muY_t11 y1 y2 y3 ^ 2 * deltaY y1 y2 y3 y4 2 2 -
          ((5513 : ℝ) / 5200 * (2.52 - y1)) ^ 2) := by
      unfold pTau687; dsimp only
      rw [c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_pSq, c_evalPoly_mul, c_evalPoly_const,
        c_evalPoly_pSq, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_sub, c_evalPoly_const,
        hD, hMU, hctx.hy1]
      push_cast; ring
    rw [heval] at hpos
    have hdiff : 0 < muY_t11 y1 y2 y3 ^ 2 * deltaY y1 y2 y3 y4 2 2 -
        ((5513 : ℝ) / 5200 * (2.52 - y1)) ^ 2 := by linarith
    have hmu_pos : 0 < muY_t11 y1 y2 y3 := by unfold muY_t11; linarith
    have hrhs_nn : 0 ≤ (5513 : ℝ) / 5200 * (2.52 - y1) := by linarith
    have hd_pos : 0 < deltaY y1 y2 y3 y4 2 2 := by
      have hsq : 0 < muY_t11 y1 y2 y3 ^ 2 * deltaY y1 y2 y3 y4 2 2 := by
        linarith [sq_nonneg ((5513 : ℝ) / 5200 * (2.52 - y1))]
      exact pos_of_mul_pos_right hsq (sq_nonneg _)
    have hsqrt_sq : (Real.sqrt (deltaY y1 y2 y3 y4 2 2) * muY_t11 y1 y2 y3) ^ 2 =
        muY_t11 y1 y2 y3 ^ 2 * deltaY y1 y2 y3 y4 2 2 := by
      rw [mul_pow, Real.sq_sqrt hd_pos.le]; ring
    have hsqrt_gt : (5513 : ℝ) / 5200 * (2.52 - y1) <
        Real.sqrt (deltaY y1 y2 y3 y4 2 2) * muY_t11 y1 y2 y3 := by
      have hlt : ((5513 : ℝ) / 5200 * (2.52 - y1)) ^ 2 <
          (Real.sqrt (deltaY y1 y2 y3 y4 2 2) * muY_t11 y1 y2 y3) ^ 2 := by linarith
      have hprod_nn : 0 ≤ Real.sqrt (deltaY y1 y2 y3 y4 2 2) * muY_t11 y1 y2 y3 := by positivity
      have habs := sq_lt_sq.mp hlt
      rw [abs_of_nonneg hrhs_nn, abs_of_nonneg hprod_nn] at habs
      exact habs
    have hsol_lt := sol0_lt_5513
    have h0v : h0 = (1.26 : ℝ) := rfl
    have hft : -((5513 : ℝ) / 5200 * (2.52 - y1)) ≤ flatTerm_t11 y1 := by
      unfold flatTerm_t11; rw [h0v]
      have hden : (2 : ℝ) * 1.26 - 2 = 52 / 100 := by norm_num
      have hnum : y1 - 2 * 1.26 = -(2.52 - y1) := by ring
      rw [hden, hnum]
      have hprod : sol0 * (2.52 - y1) ≤ (5513 : ℝ) / 10000 * (2.52 - y1) :=
        mul_le_mul_of_nonneg_right hsol_lt.le (by linarith)
      linarith
    unfold yOfX taudX_t11 flatTermX_t11; rw [hsq1, hsq2, hsq3]
    change (0 : ℝ) < flatTerm_t11 y1 + Real.sqrt (deltaY y1 y2 y3 y4 2 2) * muY_t11 y1 y2 y3
    linarith
  · left
    rw [← pD1Pos687_lit_eq, c_evalPoly_trim] at hpos
    have hD := eval687_pD hctx; have hDP := eval687_pDP hctx; have hMU := eval687_pMU hctx
    set d := deltaY y1 y2 y3 y4 2 2
    set A := (-0.07 : ℝ) * d + (1 / 2 : ℝ) * muY_t11 y1 y2 y3 *
        (yOfX deltaX1_t11 y1 y2 y3 y4 2 2 * 2 * y1)
    have hAeval : evalPoly pA687_lit t = (200 : ℝ) * (40000 : ℝ) ^ 3 * A := by
      rw [← pA687_lit_eq, c_evalPoly_trim]; unfold pA687
      rw [c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_mul, c_evalPoly_const, hMU, hDP, hD]
      dsimp only [d, A]; push_cast; ring
    have heval : evalPoly pD1Pos687 t = ((200 : ℝ) * (40000 : ℝ) ^ 3) ^ 2 *
        (((53 : ℝ) / 50) ^ 2 * d - A ^ 2) := by
      unfold pD1Pos687
      rw [c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_pSq, hD, hAeval]
      dsimp only [d]; push_cast; ring
    rw [heval] at hpos
    have hdiff : 0 < ((53 : ℝ) / 50) ^ 2 * d - A ^ 2 := by linarith
    have hd_pos : 0 < d := by linarith [sq_nonneg A]
    have hsqd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
    have hA_gt : -((53 : ℝ) / 50 * Real.sqrt d) < A := by
      have hsq : ((53 : ℝ) / 50 * Real.sqrt d) ^ 2 = ((53 : ℝ) / 50) ^ 2 * d := by
        rw [mul_pow, Real.sq_sqrt hd_pos.le]
      have hlt : A ^ 2 < ((53 : ℝ) / 50 * Real.sqrt d) ^ 2 := by linarith
      have hrhs_pos : 0 < (53 : ℝ) / 50 * Real.sqrt d := by positivity
      have habs := sq_lt_sq.mp hlt
      rw [abs_of_pos hrhs_pos] at habs
      exact (abs_lt.mp habs).1
    have hsol_gt := sol0_gt_5512
    have hc_lt : (53 : ℝ) / 50 < sol0 / 0.52 := by
      have h52 : (0.52 : ℝ) = 52 / 100 := by norm_num
      rw [h52]; linarith
    have hterm : (53 : ℝ) / 50 * Real.sqrt d < (sol0 / 0.52) * Real.sqrt d :=
      mul_lt_mul_of_pos_right hc_lt hsqd_pos
    unfold yOfX taudD1numX_t11 mu6X_t11; rw [hsq1, hsq2, hsq3]
    change (0 : ℝ) < A + (sol0 / 0.52) * Real.sqrt d
    linarith

end Taud687

/-- Kernel-verified negative control for Batch A2c (`BernBoxCore`): a bogus 1-leaf
    witness on the unsplit root box for `1347067436` must be rejected (`false`). -/
theorem nc_a2c_neg_taud134 :
    Kepler.Nli.T11Direct.BernBoxCore.checkLeaf
      Kepler.Nli.T11Direct.Taud134Polys.ps134
      Kepler.Nli.T11Direct.Taud134Polys.degs134
      (fun _ => (0, 0)) [(0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (1, 1)] = false := by
  decide +kernel

end Kepler.Nli.T11Direct.CloseA2c
