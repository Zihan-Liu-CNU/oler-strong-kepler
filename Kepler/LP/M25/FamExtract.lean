/-
  Kepler.Text.LP.M25.FamExtract — D8 extraction (quad part).
-/
module

public import Kepler.LP.M25.FamFg
public import Kepler.LP.M25.FamExtractCore
public import Kepler.LP.GeoCore.LpNodesCheck

@[expose] public section

set_option maxHeartbeats 4000000

namespace Kepler.Text.LP.M25.FamExtract

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (listPairs listOfDarts findFaceDarts nextEl prevEl fList)
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.Cond
open Kepler.Text.LP.GeoCore.Nodes
open Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.M25.FamFg Kepler.Text.LP.M25.FamExtractCore

theorem quad_nextEl (a b c e : ℕ) :
    nextEl ([(a, b), (b, c), (c, e), (e, a)] : List (ℕ × ℕ)) (a, b) = (b, c) := by
  simp only [nextEl, List.idxOf_cons_self, List.length_cons]
  rw [if_neg (by norm_num), List.getD_cons_succ, List.getD_cons_zero]

theorem quad_prevEl (a b c e : ℕ) :
    prevEl ([(a, b), (b, c), (c, e), (e, a)] : List (ℕ × ℕ)) (a, b) = (e, a) := by
  simp only [prevEl, List.mem_cons, List.mem_nil_iff, List.idxOf_cons_self, List.length_cons]
  rw [if_neg (by simp), if_pos trivial]
  rfl

/-- The fan face of the 4-dart is the image of the explicit 4-dart list. -/
theorem quad_face_eq (ctx : LpGeoCtx) {a b c e : ℕ}
    (hab : (a, b) ∈ listOfDarts ctx.L)
    (hfind : findFaceDarts ctx.L (a, b) = [(a, b), (b, c), (c, e), (e, a)]) :
    (hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (a, b))
      = ctx.g '' ({(a, b), (b, c), (c, e), (e, a)} : Set (ℕ × ℕ)) := by
  rw [← ctx.face_image_eq hab, ctx.list_face_eq_findFaceDarts hab]
  have hset : ({x : ℕ × ℕ | x ∈ findFaceDarts ctx.L (a, b)} : Set (ℕ × ℕ))
      = ({(a, b), (b, c), (c, e), (e, a)} : Set (ℕ × ℕ)) := by
    rw [hfind]; ext x; simp
  rw [hset]

/-- Dart membership in `listOfDarts` from the explicit face list. -/
theorem quad_dart_mem (ctx : LpGeoCtx) {a b c e : ℕ} {l : List ℕ}
    (hl : l ∈ ctx.L) (hlen : l = [a, b, c, e]) :
    (a, b) ∈ listOfDarts ctx.L ∧ (b, c) ∈ listOfDarts ctx.L ∧
      (c, e) ∈ listOfDarts ctx.L ∧ (e, a) ∈ listOfDarts ctx.L := by
  subst hlen
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact List.mem_flatten.mpr
      ⟨listPairs [a, b, c, e], List.mem_map.mpr ⟨[a, b, c, e], hl, rfl⟩, by simp [listPairs]⟩

/-- Dart membership in `listOfDarts` from the explicit 5-face list. -/
theorem pent_dart_mem (ctx : LpGeoCtx) {a b c e f : ℕ} {l : List ℕ}
    (hl : l ∈ ctx.L) (hlen : l = [a, b, c, e, f]) :
    (a, b) ∈ listOfDarts ctx.L ∧ (b, c) ∈ listOfDarts ctx.L ∧
      (c, e) ∈ listOfDarts ctx.L ∧ (e, f) ∈ listOfDarts ctx.L ∧ (f, a) ∈ listOfDarts ctx.L := by
  subst hlen
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact List.mem_flatten.mpr
      ⟨listPairs [a, b, c, e, f], List.mem_map.mpr ⟨[a, b, c, e, f], hl, rfl⟩, by simp [listPairs]⟩

/-- vPrime image decomposition (quad). -/
theorem quad_vPrime (ctx : LpGeoCtx) {a b c e : ℕ} {l : List ℕ}
    (hl : l ∈ ctx.L) (hlen : l = [a, b, c, e])
    (hfind : findFaceDarts ctx.L (a, b) = [(a, b), (b, c), (c, e), (e, a)]) :
    ∀ v : V3, v ∈ vPrime_p2 ctx.V
        ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (a, b))) ↔
      v = ctx.h a ∨ v = ctx.h b ∨ v = ctx.h c ∨ v = ctx.h e := by
  obtain ⟨hab, hbc, hce, hea⟩ := quad_dart_mem ctx hl hlen
  have ha := fst_mem_listOfElements hab
  have hb := fst_mem_listOfElements hbc
  have hc := fst_mem_listOfElements hce
  have he := fst_mem_listOfElements hea
  have hface := quad_face_eq ctx hab hfind
  intro v
  rw [hface]
  simp only [vPrime_p2, Set.mem_setOf_eq, Set.mem_image, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, w, p, (rfl | rfl | rfl | rfl), hg⟩
    · left; have := congrArg Prod.fst hg; simpa [ctx.hgdec] using this.symm
    · right; left; have := congrArg Prod.fst hg; simpa [ctx.hgdec] using this.symm
    · right; right; left; have := congrArg Prod.fst hg; simpa [ctx.hgdec] using this.symm
    · right; right; right; have := congrArg Prod.fst hg; simpa [ctx.hgdec] using this.symm
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨(ctx.hiff a).mp ha, ctx.h b, (a, b), Or.inl rfl, by rw [ctx.hgdec]⟩
    · exact ⟨(ctx.hiff b).mp hb, ctx.h c, (b, c), Or.inr (Or.inl rfl), by rw [ctx.hgdec]⟩
    · exact ⟨(ctx.hiff c).mp hc, ctx.h e, (c, e), Or.inr (Or.inr (Or.inl rfl)), by rw [ctx.hgdec]⟩
    · exact ⟨(ctx.hiff e).mp he, ctx.h a, (e, a), Or.inr (Or.inr (Or.inr rfl)), by rw [ctx.hgdec]⟩

/-- ePrime image decomposition (quad). -/
theorem quad_hedges (ctx : LpGeoCtx) {a b c e : ℕ}
    (hab : (a, b) ∈ listOfDarts ctx.L) (hbc : (b, c) ∈ listOfDarts ctx.L)
    (hce : (c, e) ∈ listOfDarts ctx.L) (hea : (e, a) ∈ listOfDarts ctx.L)
    (hfind : findFaceDarts ctx.L (a, b) = [(a, b), (b, c), (c, e), (e, a)]) :
    ∀ v w : V3, ({v, w} : Set V3) ∈ ePrime_p2 ctx.E
        ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (a, b))) ↔
      (({v, w} = ({ctx.h a, ctx.h b} : Set V3)) ∨
       ({v, w} = ({ctx.h b, ctx.h c} : Set V3)) ∨
       ({v, w} = ({ctx.h c, ctx.h e} : Set V3)) ∨
       ({v, w} = ({ctx.h e, ctx.h a} : Set V3))) := by
  have hface := quad_face_eq ctx hab hfind
  have hE : ∀ (p q : ℕ) (hpq : (p, q) ∈ listOfDarts ctx.L),
      ({ctx.h p, ctx.h q} : Set V3) ∈ ctx.E := by
    intro p q hpq
    have h := ctx.g_mem_dart1 hpq
    simp only [dart1OfFan, Set.mem_setOf_eq] at h
    rwa [ctx.hgdec (p, q)] at h
  intro v w
  rw [hface]
  simp only [ePrime_p2, Set.mem_setOf_eq]
  constructor
  · rintro ⟨x, y, hxy, -, hmem⟩
    rw [Set.mem_image] at hmem
    obtain ⟨p, (rfl | rfl | rfl | rfl), hgp⟩ := hmem
    · left
      have hg := ctx.hgdec (a, b); rw [hg] at hgp
      injection hgp with h1 h2
      rw [hxy, ← h1, ← h2]
    · right; left
      have hg := ctx.hgdec (b, c); rw [hg] at hgp
      injection hgp with h1 h2
      rw [hxy, ← h1, ← h2]
    · right; right; left
      have hg := ctx.hgdec (c, e); rw [hg] at hgp
      injection hgp with h1 h2
      rw [hxy, ← h1, ← h2]
    · right; right; right
      have hg := ctx.hgdec (e, a); rw [hg] at hgp
      injection hgp with h1 h2
      rw [hxy, ← h1, ← h2]
  · rintro (h1 | h1 | h1 | h1)
    · refine ⟨ctx.h a, ctx.h b, h1, hE a b hab, ?_⟩
      rw [Set.mem_image]
      exact ⟨(a, b), Or.inl rfl, (ctx.hgdec (a, b))⟩
    · refine ⟨ctx.h b, ctx.h c, h1, hE b c hbc, ?_⟩
      rw [Set.mem_image]
      exact ⟨(b, c), Or.inr (Or.inl rfl), (ctx.hgdec (b, c))⟩
    · refine ⟨ctx.h c, ctx.h e, h1, hE c e hce, ?_⟩
      rw [Set.mem_image]
      exact ⟨(c, e), Or.inr (Or.inr (Or.inl rfl)), (ctx.hgdec (c, e))⟩
    · refine ⟨ctx.h e, ctx.h a, h1, hE e a hea, ?_⟩
      rw [Set.mem_image]
      exact ⟨(e, a), Or.inr (Or.inr (Or.inr rfl)), (ctx.hgdec (e, a))⟩

/-- `nextDart`/`prevDart` steps on the explicit 4-face list. -/
theorem quad_nextDart (ctx : LpGeoCtx) {a b c e : ℕ}
    (hab : (a, b) ∈ listOfDarts ctx.L)
    (hfindList : findFaceDarts ctx.L (a, b) = [(a, b), (b, c), (c, e), (e, a)]) :
    GraphData.nextDart ctx.gdata (a, b) = (b, c) := by
  change GraphData.nextDart ⟨ctx.L⟩ (a, b) = (b, c)
  rw [graphData_nextDart_eq_fList hab]
  unfold fList
  rw [hfindList, quad_nextEl]

theorem quad_prevDart (ctx : LpGeoCtx) {a b c e : ℕ}
    (hab : (a, b) ∈ listOfDarts ctx.L)
    (hfindList : findFaceDarts ctx.L (a, b) = [(a, b), (b, c), (c, e), (e, a)]) :
    GraphData.prevDart ctx.gdata (a, b) = (e, a) := by
  change GraphData.prevDart ⟨ctx.L⟩ (a, b) = (e, a)
  rw [graphData_prevDart_eq_prevEl hab, hfindList]
  exact quad_prevEl a b c e

/-- **Quad extraction**: explicit face list + the dart successor/predecessor
steps (from the split tree's cyclic order) + the two `y4'` guard values imply
`quadFaceData`. -/
theorem quadFaceData_of_list (ctx : LpGeoCtx) (n : LpSplitNode) {i a b c e : ℕ} {l : List ℕ}
    (hl : l ∈ ctx.L) (hlen : l = [a, b, c, e])
    (hdart : dk ctx.gdata 4 i = (a, b))
    (hfind : findFaceDarts ctx.L (a, b) = listPairs l)
    (hsf : ∀ k, sfVert ctx n k = ctx.h (l.getD k 0))
    (hnext : GraphData.nextDart ctx.gdata (a, b) = (b, c))
    (hprev : GraphData.prevDart ctx.gdata (a, b) = (e, a))
    (hprev2 : GraphData.prevDart ctx.gdata (b, c) = (a, b))
    (hg1 : y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b))) = 3)
    (hg2 : y4pFan ctx.V ctx.E (ctx.g (a, b)) = 3) :
    quadFaceData ctx n i := by
  obtain ⟨hab, hbc, hce, hea⟩ := quad_dart_mem ctx hl hlen
  have hfindList : findFaceDarts ctx.L (a, b) = [(a, b), (b, c), (c, e), (e, a)] := by
    subst hlen; simpa [listPairs] using hfind
  have hd2' : y4pFan ctx.V ctx.E (ctx.g (a, b)) = dist (ctx.h b) (ctx.h e) :=
    y4pFan_face_diag ctx hab hprev
  have hstep := fFanPairExt_face_step ctx hab hnext
  have hd1' : y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b)))
      = dist (ctx.h a) (ctx.h c) := by
    rw [hstep]
    rw [y4pFan_face_diag ctx hbc hprev2]
    rw [dist_comm]
  have hsf0 : sfVert ctx n 0 = ctx.h a := by rw [hsf 0, hlen]; rfl
  have hsf1 : sfVert ctx n 1 = ctx.h b := by rw [hsf 1, hlen]; rfl
  have hsf2 : sfVert ctx n 2 = ctx.h c := by rw [hsf 2, hlen]; rfl
  have hsf3 : sfVert ctx n 3 = ctx.h e := by rw [hsf 3, hlen]; rfl
  unfold quadFaceData
  simp only [hsf0, hsf1, hsf2, hsf3, hdart]
  exact ⟨quad_vPrime ctx hl hlen hfindList,
    quad_hedges ctx hab hbc hce hea hfindList, hd1'.symm, hd2'.symm,
    le_of_eq hg1.symm, le_of_eq hg2.symm⟩

/-- The fan face of the 5-dart is the image of the explicit 5-dart list. -/
theorem pent_face_eq (ctx : LpGeoCtx) {a b c e f : ℕ}
    (hab : (a, b) ∈ listOfDarts ctx.L)
    (hfind : findFaceDarts ctx.L (a, b) = [(a, b), (b, c), (c, e), (e, f), (f, a)]) :
    (hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (a, b))
      = ctx.g '' ({(a, b), (b, c), (c, e), (e, f), (f, a)} : Set (ℕ × ℕ)) := by
  rw [← ctx.face_image_eq hab, ctx.list_face_eq_findFaceDarts hab]
  have hset : ({x : ℕ × ℕ | x ∈ findFaceDarts ctx.L (a, b)} : Set (ℕ × ℕ))
      = ({(a, b), (b, c), (c, e), (e, f), (f, a)} : Set (ℕ × ℕ)) := by
    rw [hfind]; ext x; simp
  rw [hset]

theorem pent_vPrime (ctx : LpGeoCtx) {a b c e f : ℕ} {l : List ℕ}
    (hl : l ∈ ctx.L) (hlen : l = [a, b, c, e, f])
    (hfind : findFaceDarts ctx.L (a, b) = [(a, b), (b, c), (c, e), (e, f), (f, a)]) :
    ∀ v : V3, v ∈ vPrime_p2 ctx.V
        ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (a, b))) ↔
      v = ctx.h a ∨ v = ctx.h b ∨ v = ctx.h c ∨ v = ctx.h e ∨ v = ctx.h f := by
  obtain ⟨hab, hbc, hce, hef, hfa⟩ := pent_dart_mem ctx hl hlen
  have ha := fst_mem_listOfElements hab
  have hb := fst_mem_listOfElements hbc
  have hc := fst_mem_listOfElements hce
  have he := fst_mem_listOfElements hef
  have hf := fst_mem_listOfElements hfa
  have hface := pent_face_eq ctx hab hfind
  intro v
  rw [hface]
  simp only [vPrime_p2, Set.mem_setOf_eq, Set.mem_image, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, w, p, (rfl | rfl | rfl | rfl | rfl), hg⟩
    · left; have := congrArg Prod.fst hg; simpa [ctx.hgdec] using this.symm
    · right; left; have := congrArg Prod.fst hg; simpa [ctx.hgdec] using this.symm
    · right; right; left; have := congrArg Prod.fst hg; simpa [ctx.hgdec] using this.symm
    · right; right; right; left; have := congrArg Prod.fst hg; simpa [ctx.hgdec] using this.symm
    · right; right; right; right; have := congrArg Prod.fst hg; simpa [ctx.hgdec] using this.symm
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨(ctx.hiff a).mp ha, ctx.h b, (a, b), Or.inl rfl, by rw [ctx.hgdec]⟩
    · exact ⟨(ctx.hiff b).mp hb, ctx.h c, (b, c), Or.inr (Or.inl rfl), by rw [ctx.hgdec]⟩
    · exact ⟨(ctx.hiff c).mp hc, ctx.h e, (c, e), Or.inr (Or.inr (Or.inl rfl)), by rw [ctx.hgdec]⟩
    · exact ⟨(ctx.hiff e).mp he, ctx.h f, (e, f), Or.inr (Or.inr (Or.inr (Or.inl rfl))), by rw [ctx.hgdec]⟩
    · exact ⟨(ctx.hiff f).mp hf, ctx.h a, (f, a), Or.inr (Or.inr (Or.inr (Or.inr rfl))), by rw [ctx.hgdec]⟩

theorem pent_hedges (ctx : LpGeoCtx) {a b c e f : ℕ}
    (hab : (a, b) ∈ listOfDarts ctx.L) (hbc : (b, c) ∈ listOfDarts ctx.L)
    (hce : (c, e) ∈ listOfDarts ctx.L) (hef : (e, f) ∈ listOfDarts ctx.L)
    (hfa : (f, a) ∈ listOfDarts ctx.L)
    (hfind : findFaceDarts ctx.L (a, b) = [(a, b), (b, c), (c, e), (e, f), (f, a)]) :
    ∀ v w : V3, ({v, w} : Set V3) ∈ ePrime_p2 ctx.E
        ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (a, b))) ↔
      (({v, w} = ({ctx.h a, ctx.h b} : Set V3)) ∨
       ({v, w} = ({ctx.h b, ctx.h c} : Set V3)) ∨
       ({v, w} = ({ctx.h c, ctx.h e} : Set V3)) ∨
       ({v, w} = ({ctx.h e, ctx.h f} : Set V3)) ∨
       ({v, w} = ({ctx.h f, ctx.h a} : Set V3))) := by
  have hface := pent_face_eq ctx hab hfind
  have hE : ∀ (p q : ℕ) (hpq : (p, q) ∈ listOfDarts ctx.L),
      ({ctx.h p, ctx.h q} : Set V3) ∈ ctx.E := by
    intro p q hpq
    have h := ctx.g_mem_dart1 hpq
    simp only [dart1OfFan, Set.mem_setOf_eq] at h
    rwa [ctx.hgdec (p, q)] at h
  intro v w
  rw [hface]
  simp only [ePrime_p2, Set.mem_setOf_eq]
  constructor
  · rintro ⟨x, y, hxy, -, hmem⟩
    rw [Set.mem_image] at hmem
    obtain ⟨p, (rfl | rfl | rfl | rfl | rfl), hgp⟩ := hmem
    · left
      have hg := ctx.hgdec (a, b); rw [hg] at hgp; injection hgp with h1 h2
      rw [hxy, ← h1, ← h2]
    · right; left
      have hg := ctx.hgdec (b, c); rw [hg] at hgp; injection hgp with h1 h2
      rw [hxy, ← h1, ← h2]
    · right; right; left
      have hg := ctx.hgdec (c, e); rw [hg] at hgp; injection hgp with h1 h2
      rw [hxy, ← h1, ← h2]
    · right; right; right; left
      have hg := ctx.hgdec (e, f); rw [hg] at hgp; injection hgp with h1 h2
      rw [hxy, ← h1, ← h2]
    · right; right; right; right
      have hg := ctx.hgdec (f, a); rw [hg] at hgp; injection hgp with h1 h2
      rw [hxy, ← h1, ← h2]
  · rintro (h1 | h1 | h1 | h1 | h1)
    · refine ⟨ctx.h a, ctx.h b, h1, hE a b hab, ?_⟩
      rw [Set.mem_image]; exact ⟨(a, b), Or.inl rfl, (ctx.hgdec (a, b))⟩
    · refine ⟨ctx.h b, ctx.h c, h1, hE b c hbc, ?_⟩
      rw [Set.mem_image]; exact ⟨(b, c), Or.inr (Or.inl rfl), (ctx.hgdec (b, c))⟩
    · refine ⟨ctx.h c, ctx.h e, h1, hE c e hce, ?_⟩
      rw [Set.mem_image]; exact ⟨(c, e), Or.inr (Or.inr (Or.inl rfl)), (ctx.hgdec (c, e))⟩
    · refine ⟨ctx.h e, ctx.h f, h1, hE e f hef, ?_⟩
      rw [Set.mem_image]; exact ⟨(e, f), Or.inr (Or.inr (Or.inr (Or.inl rfl))), (ctx.hgdec (e, f))⟩
    · refine ⟨ctx.h f, ctx.h a, h1, hE f a hfa, ?_⟩
      rw [Set.mem_image]; exact ⟨(f, a), Or.inr (Or.inr (Or.inr (Or.inr rfl))), (ctx.hgdec (f, a))⟩

/-- **Pent extraction**: explicit 5-face list + dart steps + five `y4'` guard
values imply `pentFaceData`. -/
theorem pentFaceData_of_list (ctx : LpGeoCtx) (n : LpSplitNode)
    {i a b c e f : ℕ} {l : List ℕ}
    (hl : l ∈ ctx.L) (hlen : l = [a, b, c, e, f])
    (hdart : dk ctx.gdata 5 i = (a, b))
    (hfind : findFaceDarts ctx.L (a, b) = listPairs l)
    (hsf : ∀ k, sfVert ctx n k = ctx.h (l.getD k 0))
    (hnext1 : GraphData.nextDart ctx.gdata (a, b) = (b, c))
    (hnext2 : GraphData.nextDart ctx.gdata (b, c) = (c, e))
    (hnext3 : GraphData.nextDart ctx.gdata (c, e) = (e, f))
    (hnext4 : GraphData.nextDart ctx.gdata (e, f) = (f, a))
    (hprev1 : GraphData.prevDart ctx.gdata (a, b) = (f, a))
    (hprev2 : GraphData.prevDart ctx.gdata (b, c) = (a, b))
    (hprev3 : GraphData.prevDart ctx.gdata (c, e) = (b, c))
    (hprev4 : GraphData.prevDart ctx.gdata (e, f) = (c, e))
    (hprev5 : GraphData.prevDart ctx.gdata (f, a) = (e, f))
    (hg1 : y4pFan ctx.V ctx.E (ctx.g (a, b)) = Real.sqrt 8)
    (hg2 : y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b))) = Real.sqrt 8)
    (hg3 : y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b)))) = Real.sqrt 8)
    (hg4 : y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b))))) = Real.sqrt 8)
    (hg5 : y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b)))))) = Real.sqrt 8) :
    pentFaceData ctx n i := by
  obtain ⟨hab, hbc, hce, hef, hfa⟩ := pent_dart_mem ctx hl hlen
  have hfindList : findFaceDarts ctx.L (a, b) = [(a, b), (b, c), (c, e), (e, f), (f, a)] := by
    subst hlen; simpa [listPairs] using hfind
  have hd0 : y4pFan ctx.V ctx.E (ctx.g (a, b)) = dist (ctx.h b) (ctx.h f) :=
    y4pFan_face_diag ctx hab hprev1
  have hs1 := fFanPairExt_face_step ctx hab hnext1
  have hs2 := fFanPairExt_face_step ctx hbc hnext2
  have hs3 := fFanPairExt_face_step ctx hce hnext3
  have hs4 := fFanPairExt_face_step ctx hef hnext4
  have hd1 : y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b)))
      = dist (ctx.h c) (ctx.h a) := by
    rw [hs1, y4pFan_face_diag ctx hbc hprev2]
  have hd2 : y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b))))
      = dist (ctx.h e) (ctx.h b) := by
    rw [hs1, hs2, y4pFan_face_diag ctx hce hprev3]
  have hd3 : y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b)))))
      = dist (ctx.h f) (ctx.h c) := by
    rw [hs1, hs2, hs3, y4pFan_face_diag ctx hef hprev4]
  have hd4 : y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b))))))
      = dist (ctx.h a) (ctx.h e) := by
    rw [hs1, hs2, hs3, hs4, y4pFan_face_diag ctx hfa hprev5]
  have hsf0 : sfVert ctx n 0 = ctx.h a := by rw [hsf 0, hlen]; rfl
  have hsf1 : sfVert ctx n 1 = ctx.h b := by rw [hsf 1, hlen]; rfl
  have hsf2 : sfVert ctx n 2 = ctx.h c := by rw [hsf 2, hlen]; rfl
  have hsf3 : sfVert ctx n 3 = ctx.h e := by rw [hsf 3, hlen]; rfl
  have hsf4 : sfVert ctx n 4 = ctx.h f := by rw [hsf 4, hlen]; rfl
  unfold pentFaceData
  simp only [hsf0, hsf1, hsf2, hsf3, hsf4, hdart]
  refine ⟨pent_vPrime ctx hl hlen hfindList,
    pent_hedges ctx hab hbc hce hef hfa hfindList, ?_, ?_, ?_, ?_, ?_,
    le_of_eq hg2.symm, le_of_eq hg3.symm, le_of_eq hg4.symm, le_of_eq hg5.symm, le_of_eq hg1.symm⟩
  · rw [dist_comm]; exact hd1.symm
  · rw [dist_comm]; exact hd2.symm
  · rw [dist_comm]; exact hd3.symm
  · rw [dist_comm]; exact hd4.symm
  · rw [dist_comm]; exact hd0.symm

/-- **Composed quad supply**: face-list data + guard equalities ⟹ `ineq118`
model row (via `FamFg`). -/
theorem mSatRX_ineq118_of_faceList (ctx : LpGeoCtx) (n : LpSplitNode)
    (hE : ctx.E = ESTD ctx.V) (hmain : lp_main_estimate) {i a b c e : ℕ} {l : List ℕ}
    (hi : i ∈ famIndicesX ctx.gdata .ineq118)
    (hl : l ∈ ctx.L) (hlen : l = [a, b, c, e])
    (hdart : dk ctx.gdata 4 i = (a, b))
    (hfind : findFaceDarts ctx.L (a, b) = listPairs l)
    (hsf : ∀ k, sfVert ctx n k = ctx.h (l.getD k 0))
    (hnext : GraphData.nextDart ctx.gdata (a, b) = (b, c))
    (hprev : GraphData.prevDart ctx.gdata (a, b) = (e, a))
    (hprev2 : GraphData.prevDart ctx.gdata (b, c) = (a, b))
    (hg1 : y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b))) = 3)
    (hg2 : y4pFan ctx.V ctx.E (ctx.g (a, b)) = 3) :
    mSatRX ctx.P (modelOfReal ctx.gdata .ineq118 i) :=
  mSatRX_ineq118_of_quadFaceData ctx hE hmain hi n
    (quadFaceData_of_list ctx n hl hlen hdart hfind hsf hnext hprev hprev2 hg1 hg2)

/-- **Composed pent supply**: 5-face-list data + guard equalities ⟹ `tau5h`
model row (via `FamFg`). -/
theorem mSatRX_tau5h_of_faceList (ctx : LpGeoCtx) (n : LpSplitNode)
    (hE : ctx.E = ESTD ctx.V) (hmain : lp_main_estimate) {i a b c e f : ℕ} {l : List ℕ}
    (hi : i ∈ famIndicesX ctx.gdata .tau5h)
    (hl : l ∈ ctx.L) (hlen : l = [a, b, c, e, f])
    (hdart : dk ctx.gdata 5 i = (a, b))
    (hfind : findFaceDarts ctx.L (a, b) = listPairs l)
    (hsf : ∀ k, sfVert ctx n k = ctx.h (l.getD k 0))
    (hnext1 : GraphData.nextDart ctx.gdata (a, b) = (b, c))
    (hnext2 : GraphData.nextDart ctx.gdata (b, c) = (c, e))
    (hnext3 : GraphData.nextDart ctx.gdata (c, e) = (e, f))
    (hnext4 : GraphData.nextDart ctx.gdata (e, f) = (f, a))
    (hprev1 : GraphData.prevDart ctx.gdata (a, b) = (f, a))
    (hprev2 : GraphData.prevDart ctx.gdata (b, c) = (a, b))
    (hprev3 : GraphData.prevDart ctx.gdata (c, e) = (b, c))
    (hprev4 : GraphData.prevDart ctx.gdata (e, f) = (c, e))
    (hprev5 : GraphData.prevDart ctx.gdata (f, a) = (e, f))
    (hg1 : y4pFan ctx.V ctx.E (ctx.g (a, b)) = Real.sqrt 8)
    (hg2 : y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b))) = Real.sqrt 8)
    (hg3 : y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b)))) = Real.sqrt 8)
    (hg4 : y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b))))) = Real.sqrt 8)
    (hg5 : y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b)))))) = Real.sqrt 8) :
    mSatRX ctx.P (modelOfReal ctx.gdata .tau5h i) :=
  mSatRX_tau5h_of_pentFaceData ctx hE hmain hi n
    (pentFaceData_of_list ctx n hl hlen hdart hfind hsf hnext1 hnext2 hnext3 hnext4
      hprev1 hprev2 hprev3 hprev4 hprev5 hg1 hg2 hg3 hg4 hg5)


end Kepler.Text.LP.M25.FamExtract
