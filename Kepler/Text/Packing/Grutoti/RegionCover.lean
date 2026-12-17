/-
Kepler.Text.Packing.Grutoti.RegionCover — Truncation finiteness, Rogers/mcell cover,
and P1-P4 extremal bounds (`p23_region_data_full`) for `GRUTOTI`.
-/

module

public import Kepler.Text.Packing.Grutoti.BisectorRegion

@[expose] public section

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ### B5 kit: the truncation family is finite -/

/-- the `barV V 3` lists truncating to `[u0, u1]` (HL `Ss`) -/
def p23Fam (V : Set V3) (u0 u1 : V3) : Set (List V3) :=
  {vl | barV V 3 vl ∧ truncateSimplex 1 vl = [u0, u1]}

/-- HOL `BARV_3_IMP_FINITE_lemma1` (QZYZMJC.hl:62; private copy — the PA15
original is private): two list points of a `barV V 3` simplex over a
saturated packing are less than `4` apart. -/
private theorem p23_barV3ImpFinite1 {V : Set V3} {ul : List V3} {u v : V3}
    (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul)
    (huv : {u, v} ⊆ setOfList ul) : dist u v < 4 := by
  obtain ⟨a, ha1, _ha2, _ha3⟩ := VORONOI_LIST_3_SINGLETON_EXPLICIT V ul hp hs hb
  have hamem : a ∈ voronoiList V ul := by rw [ha1]; exact rfl
  have key : ∀ s ∈ setOfList ul, dist a s < 2 := by
    intro s hsmem
    obtain ⟨y, hyV, hyd⟩ := hs a
    have hmem : a ∈ ⋂₀ {voronoiClosed V w | w ∈ setOfList ul} := hamem
    have has : a ∈ voronoiClosed V s :=
      Set.mem_sInter.mp hmem (voronoiClosed V s) ⟨s, hsmem, rfl⟩
    have h1 : dist a s ≤ dist a y := by
      simpa only [voronoiClosed, Set.mem_setOf_eq] using has y hyV
    calc dist a s ≤ dist a y := h1
      _ < 2 := hyd
  have hdu : dist a u < 2 := key u (huv (by simp))
  have hdv : dist a v < 2 := key v (huv (by simp))
  calc dist u v ≤ dist u a + dist a v := dist_triangle u a v
    _ < 4 := by rw [dist_comm u a]; linarith

/-- HOL `BARV_3_IMP_FINITE_lemma2` (QZYZMJC.hl:104; private copy): the whole
list sits in the radius-`4` ball around any of its points. -/
private theorem p23_barV3ImpFinite2 {V : Set V3} {ul : List V3} {v : V3}
    (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul) (hv : v ∈ setOfList ul) :
    setOfList ul ⊆ Metric.ball v 4 := by
  intro s hsmem
  refine p23_barV3ImpFinite1 hp hs hb ?_
  intro x hx
  rcases (by simpa using hx : x = s ∨ x = v) with hx1 | hx1
  · rw [hx1]
    exact hsmem
  · rw [hx1]
    exact hv

/-- HL B5 (GRUTOTI.hl:1334-1402): the truncation family is finite — its
members are 4-lists drawn from `V ∩ ball u0 4`, finite by saturation. -/
theorem p23_family_finite (V : Set V3) (u0 u1 : V3)
    (hp : Packing V) (hs : saturated V) : (p23Fam V u0 u1).Finite := by
  have hf : (V ∩ Metric.ball u0 4).Finite := p23_finite_inter_ball V hp u0 4
  have hprod : ((V ∩ Metric.ball u0 4) ×ˢ ((V ∩ Metric.ball u0 4) ×ˢ
      ((V ∩ Metric.ball u0 4) ×ˢ (V ∩ Metric.ball u0 4)))).Finite :=
    hf.prod (hf.prod (hf.prod hf))
  have himg : Set.Finite ((fun p : V3 × (V3 × (V3 × V3)) =>
      [p.1, p.2.1, p.2.2.1, p.2.2.2]) '' ((V ∩ Metric.ball u0 4) ×ˢ ((V ∩ Metric.ball u0 4) ×ˢ
      ((V ∩ Metric.ball u0 4) ×ˢ (V ∩ Metric.ball u0 4))))) := Set.Finite.image _ hprod
  refine himg.subset ?_
  intro vl hvl
  obtain ⟨hb, htr⟩ := hvl
  obtain ⟨v0, v1, v2, v3, hv⟩ := BARV_3_EXPLICIT V vl hb
  subst hv
  have hsub : setOfList [v0, v1, v2, v3] ⊆ Metric.ball v0 4 :=
    p23_barV3ImpFinite2 hp hs hb (by simp [setOfList])
  have hVsub : setOfList [v0, v1, v2, v3] ⊆ V := BARV_SUBSET V 3 _ hb
  have hmem : ∀ i : V3, i ∈ setOfList [v0, v1, v2, v3] →
      i ∈ V ∩ Metric.ball u0 4 := by
    intro i hi
    have hvi : i ∈ Metric.ball v0 4 := hsub hi
    have hv0 : v0 = u0 := by
      have h1 : truncateSimplex 1 [v0, v1, v2, v3] = [v0, v1] :=
        (TRUNCATE_SIMPLEX_EXPLICIT_1 v0 v1 v2 v3).2.2
      rw [h1] at htr
      exact (List.cons.injEq v0 [v1] u0 [u1] |>.mp htr).1
    rw [hv0] at hvi
    exact ⟨hVsub hi, hvi⟩
  refine ⟨(v0, (v1, (v2, v3))), ?_, rfl⟩
  simp only [Set.mem_prod, Set.mem_inter_iff]
  exact ⟨hmem v0 (by simp [setOfList]), ⟨hmem v1 (by simp [setOfList]),
    ⟨hmem v2 (by simp [setOfList]), hmem v3 (by simp [setOfList])⟩⟩⟩

/-- the head of a family list is `u0` -/
theorem p23_hdV_eq_u0 {V : Set V3} {u0 u1 : V3} {vl : List V3}
    (hvl : vl ∈ p23Fam V u0 u1) : hdV vl = u0 := by
  obtain ⟨hb, htr⟩ := hvl
  obtain ⟨v0, v1, v2, v3, hv⟩ := BARV_3_EXPLICIT V vl hb
  subst hv
  have h1 : truncateSimplex 1 [v0, v1, v2, v3] = [v0, v1] :=
    (TRUNCATE_SIMPLEX_EXPLICIT_1 v0 v1 v2 v3).2.2
  rw [h1] at htr
  exact (List.cons.injEq v0 [v1] u0 [u1] |>.mp htr).1

/-- the second entry of a family list is `u1` -/
theorem p23_hdTail_eq_u1 {V : Set V3} {u0 u1 : V3} {vl : List V3}
    (hvl : vl ∈ p23Fam V u0 u1) : hdV vl.tail = u1 := by
  obtain ⟨hb, htr⟩ := hvl
  obtain ⟨v0, v1, v2, v3, hv⟩ := BARV_3_EXPLICIT V vl hb
  subst hv
  have h1 : truncateSimplex 1 [v0, v1, v2, v3] = [v0, v1] :=
    (TRUNCATE_SIMPLEX_EXPLICIT_1 v0 v1 v2 v3).2.2
  rw [h1] at htr
  exact (List.cons.injEq v1 [] u1 [] |>.mp
    (List.cons.injEq v0 [v1] u0 [u1] |>.mp htr).2).1

/-- the `mcell` dispatch folds into the `≤ 4` range -/
theorem p23_mcell_reduce (i : ℕ) (V : Set V3) (ul : List V3) :
    mcell i V ul = mcell (min i 4) V ul := by
  rcases Nat.lt_or_ge i 4 with hlt | hle
  · rw [min_eq_left (le_of_lt hlt)]
  · rw [min_eq_right hle, (MCELL_EXPLICIT i V ul).2.2.2.2 hle,
      (MCELL_EXPLICIT 4 V ul).2.2.2.2 (Nat.le_refl 4)]

/-! ### B5 kit: the interface is convex and the `affGeAlt` witness is a
segment point -/

/-- the closed Voronoi cells are convex (halfspace form of the two-distance
comparison) -/
private theorem p23_voronoiClosed_convex (V : Set V3) (w : V3) :
    Convex ℝ (voronoiClosed V w) := by
  intro x hx y hy a b ha0 hb0 hab
  simp only [voronoiClosed, Set.mem_setOf_eq] at hx hy ⊢
  intro z hz
  have key : ∀ p : V3, dist p w ≤ dist p z ↔
      2 * (inner ℝ p (z - w)) ≤ ‖z‖ ^ 2 - ‖w‖ ^ 2 := by
    intro p
    have expand : ∀ p q : V3, inner ℝ (p - q) (p - q)
        = inner ℝ p p - 2 * inner ℝ p q + inner ℝ q q := by
      intro p q
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm q p]
      ring
    have hiff : (dist p w) ^ 2 ≤ (dist p z) ^ 2 ↔ dist p w ≤ dist p z :=
      pow_le_pow_iff_left₀ (a := dist p w) (b := dist p z) (n := 2)
        dist_nonneg dist_nonneg two_ne_zero
    rw [← hiff, dist_eq_norm, dist_eq_norm]
    repeat rw [← real_inner_self_eq_norm_sq]
    rw [expand p w, expand p z]
    have hsplit : inner ℝ p (z - w) = inner ℝ p z - inner ℝ p w := by
      rw [inner_sub_right]
    constructor
    · intro hle
      linarith
    · intro hle
      linarith
  have hw := (key x).mp (hx z hz)
  have hy2 := (key y).mp (hy z hz)
  have hcx : inner ℝ (a • x + b • y) (z - w)
      = a * (inner ℝ x (z - w)) + b * (inner ℝ y (z - w)) := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [key, hcx]
  have h1 : a * (2 * inner ℝ x (z - w)) ≤ a * (‖z‖ ^ 2 - ‖w‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hw ha0
  have h2 : b * (2 * inner ℝ y (z - w)) ≤ b * (‖z‖ ^ 2 - ‖w‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hy2 hb0
  have h3 : 2 * (a * inner ℝ x (z - w) + b * inner ℝ y (z - w))
      = a * (2 * inner ℝ x (z - w)) + b * (2 * inner ℝ y (z - w)) := by ring
  have hD : a * (‖z‖ ^ 2 - ‖w‖ ^ 2) + b * (‖z‖ ^ 2 - ‖w‖ ^ 2) = ‖z‖ ^ 2 - ‖w‖ ^ 2 := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- the edge interface `voronoiList V [u0, u1]` is convex -/
private theorem p23_convex_interface (V : Set V3) (u0 u1 : V3) :
    Convex ℝ (voronoiList V [u0, u1]) := by
  rw [p23_voronoiList_pair V u0 u1]
  exact (p23_voronoiClosed_convex V u0).inter (p23_voronoiClosed_convex V u1)

/-- interface points are at least half the edge length from `u0` (Pythagoras
on the bisector, HL XYOFCGX tail) -/
private theorem p23_bis_lower (u0 u1 : V3) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) {w : V3}
    (hw : w ∈ voronoiList V [u0, u1]) : dist u0 u1 / 2 ≤ dist u0 w := by
  have hbis : w ∈ p23Bis u0 u1 := p23_voronoiList_sub_bis V u0 u1 hu0 hu1 hw
  have hpyth := p23_bis_pythagoras u0 u1 w hbis
  have hsq : (dist u0 u1 / 2) ^ 2 ≤ (dist u0 w) ^ 2 := by
    rw [hpyth]
    nlinarith
  exact pow_le_pow_iff_left₀ (a := dist u0 u1 / 2) (b := dist u0 w) (n := 2)
    (by positivity) dist_nonneg two_ne_zero |>.mp hsq

/-- HL B5 head (GRUTOTI.hl:1103-1290, restructured): an `affGeAlt {u0} S`
point inside `ball u0 1` is a segment point `x = (1-t)•u0 + t•w` with
`w ∈ S`, `t ∈ [0,1]`. The negative-weight arm dies against the packing
bound `dist u0 u1 ≥ 2` plus Pythagoras on the bisector. -/
private theorem p23_seg_of_affGeAlt (V : Set V3) (u0 u1 : V3)
    (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hne : u0 ≠ u1)
    (hneS : (voronoiList V [u0, u1]).Nonempty) (x : V3)
    (hxW : affGeAlt {u0} (voronoiList V [u0, u1]) x) (hball : dist x u0 < 1) :
    ∃ w : V3, w ∈ voronoiList V [u0, u1] ∧
      x ∈ convexHull ℝ ({u0, w} : Set V3) := by
  -- unpack the affGeAlt witness
  obtain ⟨f, q, qfin, qsub, hxeq, hqnn, hsum⟩ := hxW
  have hTfin : (({u0} ∪ q : Set V3)).Finite := Set.Finite.insert u0 qfin
  haveI hdecU : DecidablePred (· ∈ ({u0} ∪ q : Set V3)) := Classical.decPred _
  obtain ⟨Q, hQdef⟩ : ∃ Q : Finset V3, Q = hTfin.toFinset := ⟨_, rfl⟩
  have hu0Q : u0 ∈ Q := by
    rw [hQdef]
    exact (Set.Finite.mem_toFinset hTfin).mpr
      (Set.mem_union_left q (Set.mem_singleton u0))
  have hxsum : x = ∑ v ∈ Q, f v • v := by
    rw [hQdef]
    have h1 : linCombo ({u0} ∪ q) f = ∑ v ∈ hTfin.toFinset, f v • v := dif_pos hTfin
    rw [hxeq, h1]
  have hsum1 : ∑ v ∈ Q, f v = 1 := by
    rw [hQdef]
    have h1 : setSum ({u0} ∪ q) f = ∑ v ∈ hTfin.toFinset, f v := dif_pos hTfin
    exact h1.symm.trans hsum
  -- the sum splits off the u0-term
  have hsumsplit : ∑ v ∈ Q, f v = f u0 + ∑ v ∈ Q.erase u0, f v := by
    have hEq : Q.erase u0 ∪ {u0} = Q := by
      refine Finset.ext fun z => ?_
      by_cases hz : z = u0
      · subst hz
        simp [hu0Q]
      · simp [hz, hu0Q]
    have hdis : Disjoint (Q.erase u0) ({u0} : Finset V3) := by simp
    have hsu := Finset.sum_union (h := hdis) (f := f)
    calc ∑ v ∈ Q, f v = ∑ v ∈ (Q.erase u0 ∪ {u0} : Finset V3), f v := by rw [hEq]
      _ = ∑ v ∈ Q.erase u0, f v + ∑ v ∈ ({u0} : Finset V3), f v := hsu
      _ = ∑ v ∈ Q.erase u0, f v + f u0 := by rw [Finset.sum_singleton]
      _ = f u0 + ∑ v ∈ Q.erase u0, f v := add_comm _ _
  have hxsplit : x = f u0 • u0 + ∑ v ∈ Q.erase u0, f v • v := by
    have hEq : Q.erase u0 ∪ {u0} = Q := by
      refine Finset.ext fun z => ?_
      by_cases hz : z = u0
      · subst hz
        simp [hu0Q]
      · simp [hz, hu0Q]
    have hdis : Disjoint (Q.erase u0) ({u0} : Finset V3) := by simp
    have hsu := Finset.sum_union (h := hdis)
      (f := fun v : V3 => f v • v)
    calc x = ∑ v ∈ Q, f v • v := hxsum
      _ = ∑ v ∈ (Q.erase u0 ∪ {u0} : Finset V3), f v • v := by rw [hEq]
      _ = ∑ v ∈ Q.erase u0, f v • v + ∑ v ∈ ({u0} : Finset V3), f v • v := hsu
      _ = ∑ v ∈ Q.erase u0, f v • v + f u0 • u0 := by rw [Finset.sum_singleton]
      _ = f u0 • u0 + ∑ v ∈ Q.erase u0, f v • v := add_comm _ _
  have hqmem : ∀ v ∈ Q.erase u0, v ∈ q := by
    intro v hv
    have hvQ : v ∈ Q := Finset.mem_of_mem_erase hv
    have hvne : v ≠ u0 := Finset.ne_of_mem_erase hv
    rw [hQdef] at hvQ
    have hvU : v ∈ ({u0} ∪ q : Set V3) := (Set.Finite.mem_toFinset hTfin).mp hvQ
    rcases hvU with h | h
    · exact absurd (by rw [Set.mem_singleton_iff] at h; exact h ▸ hvne) (by simp)
    · exact h
  -- t := the total weight on the interface points
  set t := ∑ v ∈ Q.erase u0, f v with htdef
  have htnonneg : 0 ≤ t := Finset.sum_nonneg (fun v hv => hqnn v (hqmem v hv))
  have hkey : f u0 + t = 1 := by rw [htdef, ← hsumsplit, hsum1]
  have htsum : t = 1 - f u0 := by linarith
  -- f u0 < 0 (i.e. t > 1) is excluded by the ball bound + the packing lower bound
  have hexcl : ¬ (f u0 < 0) := by
    intro hf0
    have ht1 : 1 < t := by linarith
    have ht0' : 0 < t := by linarith
    have htne : t ≠ 0 := ne_of_gt ht0'
    have hyexpand : ∑ v ∈ Q.erase u0, (f v / t) • v
        = t⁻¹ • ∑ v ∈ Q.erase u0, f v • v := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [smul_smul]
      congr 1
      field_simp
    have hyS : (∑ v ∈ Q.erase u0, (f v / t) • v) ∈ voronoiList V [u0, u1] := by
      refine Convex.sum_mem (p23_convex_interface V u0 u1) ?_ ?_ ?_
      · intro v hv
        exact div_nonneg (hqnn v (hqmem v hv)) ht0'.le
      · rw [show ∑ v ∈ Q.erase u0, f v / t = (∑ v ∈ Q.erase u0, f v) / t from by
            rw [Finset.sum_div], htdef]
        exact div_self (ne_of_gt ht0')
      · intro v hv
        exact qsub (hqmem v hv)
    have hxx : x - u0 = t • ((∑ v ∈ Q.erase u0, (f v / t) • v) - u0) := by
      rw [hxsplit, hyexpand, htdef]
      have hf0t : f u0 = 1 - t := by linarith
      rw [hf0t, smul_sub, smul_smul, mul_inv_cancel₀ htne, one_smul]
      module
    have hnorm : dist x u0 = t * dist u0 (∑ v ∈ Q.erase u0, (f v / t) • v) := by
      rw [dist_eq_norm, hxx, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : (0:ℝ) < t)]
      rw [dist_eq_norm, norm_sub_rev]
    have hlow : dist u0 u1 / 2 ≤ dist u0 (∑ v ∈ Q.erase u0, (f v / t) • v) :=
      p23_bis_lower u0 u1 hu0 hu1 hyS
    have hd2 : 2 ≤ dist u0 u1 := Packing.dist_ge_two hp hu0 hu1 hne
    rw [hnorm] at hball
    have hge : (1 : ℝ) ≤ dist u0 u1 / 2 := by linarith
    have hmul : t * (dist u0 u1 / 2) ≤ t * dist u0 (∑ v ∈ Q.erase u0, (f v / t) • v) :=
      mul_le_mul_of_nonneg_left hlow ht0'.le
    have hge2 : t * 1 ≤ t * (dist u0 u1 / 2) :=
      mul_le_mul_of_nonneg_left hge ht0'.le
    rw [mul_one] at hge2
    linarith
  -- so f u0 ≥ 0 and t = 1 - f u0 ≤ 1
  have hf0pos : 0 ≤ f u0 := le_of_not_gt hexcl
  have ht1' : t ≤ 1 := by linarith
  by_cases ht0 : t = 0
  · -- x = u0
    have hxu0 : x = u0 := by
      have hzero : ∑ v ∈ Q.erase u0, f v = 0 := by rw [← htdef]; exact ht0
      have heach : ∀ v ∈ Q.erase u0, f v = 0 := by
        intro v hv
        exact (Finset.sum_eq_zero_iff_of_nonneg
          (fun v hv => hqnn v (hqmem v hv))).mp hzero v hv
      have htail : ∑ v ∈ Q.erase u0, f v • v = 0 :=
        Finset.sum_eq_zero (fun v hv => by rw [heach v hv, zero_smul])
      have hfu0 : f u0 = 1 := by rw [← hkey, ht0, add_zero]
      rw [hxsplit, htail, hfu0, one_smul, add_zero]
    refine ⟨hneS.choose, hneS.choose_spec, ?_⟩
    rw [hxu0, convexHull_pair]
    exact ⟨1, 0, by norm_num, by norm_num, by norm_num, by simp⟩
  · -- x = (1 - t) • u0 + t • w with w ∈ S
    have htpos : 0 < t := lt_of_le_of_ne htnonneg (Ne.symm ht0)
    refine ⟨∑ v ∈ Q.erase u0, (f v / t) • v, ?_, ?_⟩
    · refine Convex.sum_mem (p23_convex_interface V u0 u1)
        (fun v hv => div_nonneg (hqnn v (hqmem v hv)) htpos.le) ?_
        (fun v hv => qsub (hqmem v hv))
      rw [show ∑ v ∈ Q.erase u0, f v / t = (∑ v ∈ Q.erase u0, f v) / t from by
          rw [Finset.sum_div], htdef]
      exact div_self (ne_of_gt htpos)
    · have hc : convexHull ℝ ({u0, ∑ v ∈ Q.erase u0, (f v / t) • v} : Set V3)
          = segment ℝ u0 (∑ v ∈ Q.erase u0, (f v / t) • v) := convexHull_pair _ _
      rw [hc]
      have hyexpand : t • (∑ v ∈ Q.erase u0, (f v / t) • v)
          = ∑ v ∈ Q.erase u0, f v • v := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [smul_smul]
        congr 1
        field_simp
      refine ⟨1 - t, t, by linarith, htpos.le, by linarith, ?_⟩
      have hf0t : f u0 = 1 - t := by linarith
      rw [hyexpand, ← hf0t]
      exact hxsplit.symm


/-! ### B5 kit: the cover C ⊆ ⋃₀ rogers-family and the mcell cover -/

/-- `u0` (the family-list head `ω0`) belongs to every rogers simplex of the
family -/
private theorem p23_u0_mem_rogers (V : Set V3) (u0 u1 : V3) {vl : List V3}
    (hvl : vl ∈ p23Fam V u0 u1) : u0 ∈ rogers V vl := by
  have hlen : vl.length = 4 := hvl.1.1
  have h0 : omegaListN V vl 0 = u0 := by
    have hzero : omegaListN V vl 0 = hdV vl := rfl
    rw [hzero, p23_hdV_eq_u0 hvl]
  rw [← h0]
  refine subset_convexHull ℝ _ (Set.mem_image_of_mem _ ?_)
  refine Set.mem_setOf.mpr ?_
  omega

/-- the interface sits in the rogers union over the family (via
`grutoti_vor_cover`: each member hull `{ω1, ω2, ω3}` is inside `rogers`) -/
private theorem p23_S_sub_rogers (V : Set V3) (u0 u1 : V3)
    (hp : Packing V) (hs : saturated V) (hbar : barV V 1 [u0, u1]) :
    voronoiList V [u0, u1] ⊆ ⋃₀ {rogers V vl | vl ∈ p23Fam V u0 u1} := by
  rw [grutoti_vor_cover V u0 u1 hp hs hbar]
  intro w hw
  rw [Set.mem_sUnion] at hw
  obtain ⟨t, ht, hw⟩ := hw
  rw [Set.mem_setOf_eq] at ht
  obtain ⟨vl, hvl, rfl⟩ := ht
  have hlen : vl.length = 4 := hvl.1.1
  refine ⟨rogers V vl, ⟨vl, hvl, rfl⟩, ?_⟩
  have hsub : ({omegaListN V vl 1, omegaListN V vl 2, omegaListN V vl 3} : Set V3) ⊆
      (omegaListN V vl '' {j : ℕ | j < vl.length}) := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact Set.mem_image_of_mem _ (Set.mem_setOf.mpr (by omega))
    · exact Set.mem_image_of_mem _ (Set.mem_setOf.mpr (by omega))
    · exact Set.mem_image_of_mem _ (Set.mem_setOf.mpr (by omega))
  exact convexHull_mono (𝕜 := ℝ) hsub hw

/-- HL B5 (GRUTOTI.hl:1103-1290): the region `C` is covered by the rogers
simplices of the family. -/
theorem p23_C_sub_rogers (V : Set V3) (u0 u1 : V3)
    (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hne : u0 ≠ u1)
    (hhl : hl [u0, u1] < Real.sqrt 2)
    (hs : saturated V) (hbar : barV V 1 [u0, u1]) (c : ℝ)
    (hcovW : ∀ x, x ∈ rconeGt u0 u1 c →
      affGeAlt {u0} (voronoiList V [u0, u1]) x) :
    Metric.ball u0 1 ∩ rconeGt u0 u1 c ⊆ ⋃₀ {rogers V vl | vl ∈ p23Fam V u0 u1} := by
  have hneS : (voronoiList V [u0, u1]).Nonempty :=
    ⟨u0 + (1 / 2 : ℝ) • (u1 - u0), p23_midpoint_mem_voronoiList V u0 u1 hp hu0 hu1 hne hhl⟩
  intro z hz
  obtain ⟨hball, hrcone⟩ := hz
  obtain ⟨w, hwS, zhull⟩ := p23_seg_of_affGeAlt V u0 u1 hp hu0 hu1 hne hneS z
    (hcovW z hrcone) (by rw [Metric.mem_ball] at hball; exact hball)
  have hwU : w ∈ (⋃₀ {rogers V vl | vl ∈ p23Fam V u0 u1}) :=
    p23_S_sub_rogers V u0 u1 hp hs hbar hwS
  rw [Set.mem_sUnion] at hwU
  obtain ⟨t, ht, hwR⟩ := hwU
  rw [Set.mem_setOf_eq] at ht
  obtain ⟨vl, hvl, rfl⟩ := ht
  rw [Set.mem_sUnion]
  refine ⟨rogers V vl, ⟨vl, hvl, rfl⟩, ?_⟩
  refine convexHull_min ?_ (convex_convexHull ℝ _) zhull
  have hu0r : u0 ∈ rogers V vl := p23_u0_mem_rogers V u0 u1 hvl
  refine Set.union_subset (Set.singleton_subset_iff.mpr hu0r) ?_
  rw [Set.singleton_subset_iff]
  exact hwR


/-- HL B5 (GRUTOTI.hl:1295-1537): the mcell cover over `C`. Every cell
meeting `C` in positive measure is a `k ≥ 2` cell over a family list. The
`k = 0/1` arms die against the shape of `mcell0`/`mcell1` and the two cone
inclusions of `p23_region_exists_c`; the identification of the cell is
`AJRIPQN` (PA17). -/
theorem p23_cover_C (V : Set V3) (u0 u1 : V3)
    (hs : saturated V) (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hne : u0 ≠ u1)
    (c : ℝ)
    (hcovHl : ∀ x, x ∈ rconeGt u0 u1 c → x ∈ rconeGt u0 u1 (hl [u0, u1] / Real.sqrt 2))
    (hcover : Metric.ball u0 1 ∩ rconeGt u0 u1 c ⊆
      ⋃₀ {rogers V vl | vl ∈ p23Fam V u0 u1}) (X : Set V3)
    (hX : X ∈ mcellSet V) (hnull : ¬ nullSet (X ∩ (Metric.ball u0 1 ∩ rconeGt u0 u1 c))) :
    ∃ k vl, 2 ≤ k ∧ barV V 3 vl ∧ X = mcell k V vl ∧ truncateSimplex 1 vl = [u0, u1] := by
  obtain ⟨i', ul, hXeq, hbarul⟩ := Set.mem_setOf_eq.mp hX
  set C := (Metric.ball u0 1 ∩ rconeGt u0 u1 c : Set V3) with hCdef
  have hne0 : volume (X ∩ C) ≠ 0 := hnull
  have hsub : X ∩ C ⊆ X ∩ ⋃₀ {rogers V vl | vl ∈ p23Fam V u0 u1} :=
    fun z hz => ⟨hz.1, hcover hz.2⟩
  have hne1 : volume (X ∩ ⋃₀ {rogers V vl | vl ∈ p23Fam V u0 u1}) ≠ 0 :=
    fun h0 => hne0 (measure_mono_null hsub h0)
  -- split the union over the finite family
  have hfam : (p23Fam V u0 u1).Finite := p23_family_finite V u0 u1 hp hs
  have hAfin : ({rogers V vl | vl ∈ p23Fam V u0 u1} : Set (Set V3)).Finite :=
    Set.Finite.image _ hfam
  have hsplit : X ∩ ⋃₀ {rogers V vl | vl ∈ p23Fam V u0 u1}
      = ⋃₀ ((fun t : Set V3 => X ∩ t) '' {rogers V vl | vl ∈ p23Fam V u0 u1}) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_sUnion, Set.mem_image]
    constructor
    · rintro ⟨hzX, t, ht, hzt⟩
      exact ⟨X ∩ t, ⟨t, ht, rfl⟩, hzX, hzt⟩
    · rintro ⟨u, ⟨t, ht, rfl⟩, hzX, hzt⟩
      exact ⟨hzX, t, ht, hzt⟩
  have hIfin : (((fun t : Set V3 => X ∩ t) '' {rogers V vl | vl ∈ p23Fam V u0 u1} :
      Set (Set V3))).Finite := hAfin.image _
  have hex : ∃ u ∈ ((fun t : Set V3 => X ∩ t) '' {rogers V vl | vl ∈ p23Fam V u0 u1} :
      Set (Set V3)), volume u ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hkeys : volume (⋃ i ∈ ((fun t : Set V3 => X ∩ t) ''
        {rogers V vl | vl ∈ p23Fam V u0 u1} : Set (Set V3)),
        (fun u : Set V3 => u) i) = 0 ↔ ∀ u ∈ ((fun t : Set V3 => X ∩ t) ''
        {rogers V vl | vl ∈ p23Fam V u0 u1} : Set (Set V3)), volume u = 0 :=
      measure_biUnion_null_iff (s := fun u : Set V3 => u)
        (I := ((fun t : Set V3 => X ∩ t) '' {rogers V vl | vl ∈ p23Fam V u0 u1} :
          Set (Set V3))) hIfin.countable
    have h0 := hkeys.mpr hall
    rw [← Set.sUnion_eq_biUnion] at h0
    rw [← hsplit] at h0
    exact hne1 h0
  obtain ⟨u, hu, hvol⟩ := hex
  rw [Set.mem_image] at hu
  obtain ⟨t, ht, rfl⟩ := hu
  obtain ⟨vl0, hvl0, rfl⟩ := Set.mem_setOf_eq.mp ht
  obtain ⟨hbarvl0, htrvl0⟩ := hvl0
  -- rogers V vl0 ⊆ ⋃_{i ≤ 4} mcell i V vl0 (SLTSTLO1) and split again
  have hsub2 : X ∩ rogers V vl0 ⊆ ⋃ i ∈ (Set.Iic 4 : Set ℕ), X ∩ mcell i V vl0 := by
    intro z hz
    obtain ⟨hzX, hzr⟩ := hz
    obtain ⟨i, hi, hzr2⟩ := SLTSTLO1 V vl0 z hs hp hbarvl0 hzr
    exact Set.mem_biUnion (Set.mem_Iic.mpr hi) ⟨hzX, hzr2⟩
  have hex2 : ∃ i ∈ (Set.Iic 4 : Set ℕ), volume (X ∩ mcell i V vl0) ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hkeys : volume (⋃ i ∈ (Set.Iic 4 : Set ℕ), X ∩ mcell i V vl0) = 0
        ↔ ∀ i ∈ (Set.Iic 4 : Set ℕ), volume (X ∩ mcell i V vl0) = 0 :=
      measure_biUnion_null_iff (s := fun i : ℕ => X ∩ mcell i V vl0)
        (I := (Set.Iic 4 : Set ℕ)) (Set.finite_Iic 4).countable
    have h0 := hkeys.mpr hall
    exact hvol (measure_mono_null hsub2 h0)
  obtain ⟨i, hi4, hvol2⟩ := hex2
  -- the uniqueness lemma (AJRIPQN, PA17)
  have hmem45 : ∀ n : ℕ, n ≤ 4 → n ∈ ({0, 1, 2, 3, 4} : Set ℕ) := by
    intro n hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have hred : X = mcell (min i' 4) V ul := by
    rw [hXeq, p23_mcell_reduce]
  have hvol3 : ¬ nullSet (mcell i V vl0 ∩ mcell (min i' 4) V ul) := by
    rw [hred] at hvol2
    rw [Set.inter_comm] at hvol2
    exact hvol2
  obtain ⟨hieq, hcell⟩ := AJRIPQN V vl0 ul i (min i' 4) hs hp hbarvl0 hbarul
    (hmem45 i (Set.mem_Iic.mp hi4))
    (hmem45 _ (min_le_iff.mpr (Or.inr (by omega))))
    hvol3
  have hXvl0 : X = mcell i V vl0 := by
    rw [hred, ← hcell, hieq]
  -- rule out i = 0, 1
  have hi2 : ¬ (i = 0 ∨ i = 1) := by
    have hlt2 : i < 2 ∨ 2 ≤ i := Nat.lt_or_ge i 2
    rcases hlt2 with hlt | hge
    · have hi01 : i = 0 ∨ i = 1 := by omega
      rcases hi01 with h0 | h1
      · -- i = 0: mcell0 = rogers \ ball(u0,√2) misses C ⊆ ball(u0,1)
        subst h0
        exfalso
        apply hnull
        rw [hXvl0, (MCELL_EXPLICIT 0 V vl0).1, mcell0, p23_hdV_eq_u0 ⟨hbarvl0, htrvl0⟩]
        have hempty : (rogers V vl0 \ Metric.ball u0 (Real.sqrt 2)) ∩ C = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro z hz
          obtain ⟨⟨_, hzball⟩, hzC⟩ := hz
          simp only [hCdef, Set.mem_inter_iff] at hzC
          have h1s2 : (1:ℝ) < Real.sqrt 2 :=
            (Real.lt_sqrt (by positivity)).mpr (by norm_num : (1:ℝ) ^ 2 < 2)
          rw [Metric.mem_ball] at hzball
          have hge : Real.sqrt 2 ≤ dist z u0 := not_lt.mp hzball
          exact absurd (Metric.mem_ball.mp hzC.1) (by linarith)
        exact measure_mono_null hempty.subset measure_empty
      · -- i = 1: mcell1 misses C ⊆ rconeGt (hl/√2)
        subst h1
        exfalso
        apply hnull
        rw [hXvl0, (MCELL_EXPLICIT 1 V vl0).2.1, mcell1,
          p23_hdTail_eq_u1 ⟨hbarvl0, htrvl0⟩, p23_hdV_eq_u0 ⟨hbarvl0, htrvl0⟩, htrvl0]
        by_cases hcond : Real.sqrt 2 ≤ hl vl0
        · rw [if_pos hcond]
          have hempty : ((rogers V vl0 ∩ Metric.closedBall u0 (Real.sqrt 2)) \
              rconeGt u0 u1 (hl [u0, u1] / Real.sqrt 2)) ∩ C = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            intro z hz
            obtain ⟨⟨_, hzcone⟩, hzC⟩ := hz
            simp only [hCdef, Set.mem_inter_iff] at hzC
            exact absurd (hcovHl z hzC.2) hzcone
          exact measure_mono_null hempty.subset measure_empty
        · rw [if_neg hcond]
          exact measure_mono_null (by simp) measure_empty
    · omega
  refine ⟨i, vl0, by omega, hbarvl0, ?_, htrvl0⟩
  rw [hXvl0]


/-! ### B6 kit: the P1-P4 extremal bounds (HL 1538-2610) -/

/-- a set inside the affine span of a coplanar set is null (convenience
re-splice of `p23_coplanar_affineSpan_null` with the triple base case) -/
theorem p23_coplanar_triple (a b c : V3) : Coplanar ℝ ({a, b, c} : Set V3) :=
  _root_.coplanar_triple (k := ℝ) a b c

/-- `mcell 3` sits in any affine span containing its 4 defining vertices. -/
private theorem p23_mcell3_sub_span {V : Set V3} {ul : List V3} {u0 u1 : V3}
    (hb : barV V 3 ul) (htr : truncateSimplex 1 ul = [u0, u1]) :
    ∀ S : Set V3, u0 ∈ (affineSpan ℝ S : Set V3) → u1 ∈ (affineSpan ℝ S : Set V3) →
      elV ul 2 ∈ (affineSpan ℝ S : Set V3) → mxi V ul ∈ (affineSpan ℝ S : Set V3) →
      mcell 3 V ul ⊆ (affineSpan ℝ S : Set V3) := by
  obtain ⟨v0, v1, v2, v3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  have hv01 : v0 = u0 ∧ v1 = u1 := by
    have h1 := (TRUNCATE_SIMPLEX_EXPLICIT_1 v0 v1 v2 v3).2.2
    rw [h1] at htr
    exact ⟨(List.cons.injEq v0 [v1] u0 [u1]).mp htr |>.1,
      (List.cons.injEq v1 [] u1 [] |>.mp ((List.cons.injEq v0 [v1] u0 [u1]).mp htr).2).1⟩
  rcases hv01 with ⟨rfl, rfl⟩
  intro S h0 h1 h2 hm
  rw [(MCELL_EXPLICIT 3 V [v0, v1, v2, v3]).2.2.2.1]
  unfold mcell3
  split
  · refine convexHull_min (𝕜 := ℝ) ?_ (AffineSubspace.convex _)
    intro z hz
    rcases hz with hz | hz
    · rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 v0 v1 v2 v3).2] at hz
      have hz' : z ∈ ({v0, v1, v2} : Set V3) := by simpa [setOfList] using hz
      rcases hz' with rfl | rfl | rfl <;> assumption
    · rw [Set.mem_singleton_iff] at hz; subst hz; exact hm
  · exact Set.empty_subset _

/-- `mcell 4` sits in any affine span containing its 4 defining vertices. -/
private theorem p23_mcell4_sub_span {V : Set V3} {ul : List V3} {u0 u1 : V3}
    (hb : barV V 3 ul) (htr : truncateSimplex 1 ul = [u0, u1]) :
    ∀ S : Set V3, u0 ∈ (affineSpan ℝ S : Set V3) → u1 ∈ (affineSpan ℝ S : Set V3) →
      elV ul 2 ∈ (affineSpan ℝ S : Set V3) → elV ul 3 ∈ (affineSpan ℝ S : Set V3) →
      mcell 4 V ul ⊆ (affineSpan ℝ S : Set V3) := by
  obtain ⟨v0, v1, v2, v3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  have hv01 : v0 = u0 ∧ v1 = u1 := by
    have h1 := (TRUNCATE_SIMPLEX_EXPLICIT_1 v0 v1 v2 v3).2.2
    rw [h1] at htr
    exact ⟨(List.cons.injEq v0 [v1] u0 [u1]).mp htr |>.1,
      (List.cons.injEq v1 [] u1 [] |>.mp ((List.cons.injEq v0 [v1] u0 [u1]).mp htr).2).1⟩
  rcases hv01 with ⟨rfl, rfl⟩
  intro S h0 h1 h2 h3
  rw [(MCELL_EXPLICIT 4 V [v0, v1, v2, v3]).2.2.2.2 (Nat.le_refl 4)]
  unfold mcell4
  split
  · refine convexHull_min (𝕜 := ℝ) ?_ (AffineSubspace.convex _)
    intro z hz
    have hz' : z ∈ ({v0, v1, v2, v3} : Set V3) := by simpa [setOfList] using hz
    rcases hz' with rfl | rfl | rfl | rfl <;> assumption
  · exact Set.empty_subset _

/-- Generic 4-vertex facet-plane exclusion: if a non-null intersection cell sits
in every affine span containing `{u0, u1, a, b}`, then `u0 ∉ affineSpan ℝ {u1, a, b}`. -/
private theorem p23_hull4_notIn_plane {X Cst : Set V3} {u0 u1 a b : V3}
    (hspan : ∀ S : Set V3, u0 ∈ (affineSpan ℝ S : Set V3) → u1 ∈ (affineSpan ℝ S : Set V3) →
      a ∈ (affineSpan ℝ S : Set V3) → b ∈ (affineSpan ℝ S : Set V3) →
      X ⊆ (affineSpan ℝ S : Set V3))
    (hnn : ¬ nullSet (X ∩ Cst)) :
    u0 ∉ (affineSpan ℝ ({u1, a, b} : Set V3)) := by
  intro hu0
  have hnull : nullSet X :=
    p23_coplanar_affineSpan_null (p23_coplanar_triple u1 a b)
      (hspan _ hu0 (mem_affineSpan (k := ℝ) (by simp))
        (mem_affineSpan (k := ℝ) (by simp)) (mem_affineSpan (k := ℝ) (by simp)))
  exact hnn (measure_mono_null Set.inter_subset_left hnull)

/-- Generic 4-vertex segment exclusion: `u0 ∉ convexHull ℝ {a, b}`. -/
private theorem p23_hull4_notIn_seg {X Cst : Set V3} {u0 u1 a b : V3}
    (hspan : ∀ S : Set V3, u0 ∈ (affineSpan ℝ S : Set V3) → u1 ∈ (affineSpan ℝ S : Set V3) →
      a ∈ (affineSpan ℝ S : Set V3) → b ∈ (affineSpan ℝ S : Set V3) →
      X ⊆ (affineSpan ℝ S : Set V3))
    (hnn : ¬ nullSet (X ∩ Cst)) :
    u0 ∉ convexHull ℝ ({a, b} : Set V3) := by
  intro hu0
  refine p23_hull4_notIn_plane hspan hnn ?_
  refine convexHull_min (𝕜 := ℝ) ?_ (AffineSubspace.convex _) hu0
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl <;> exact mem_affineSpan (k := ℝ) (by simp)

/-- C-S equality core (HL 2126-2255 restructured): if a point of the segment
`[a, b]` has cosine exactly `1` towards the edge `(u0, u1)`, then one
endpoint lies in the affine span of `{u0, u1, other}` — the plane-cells
killer behind `f3 ul < 1` / `f4 ul < 1`. -/
private theorem p23_collinear_core (u0 u1 a b : V3) (hne : u0 ≠ u1) (xx : V3)
    (hxx : xx ∈ convexHull ℝ ({a, b} : Set V3)) (hk1 : ‖xx - u0‖ ≠ 0)
    (hcs : inner ℝ (xx - u0) (u1 - u0) = ‖xx - u0‖ * ‖u1 - u0‖) :
    b ∈ (affineSpan ℝ ({u0, u1, a} : Set V3) : Set V3) ∨
      a ∈ (affineSpan ℝ ({u0, u1, b} : Set V3) : Set V3) := by
  have hk1p : 0 < ‖xx - u0‖ := lt_of_le_of_ne (norm_nonneg (xx - u0)) (Ne.symm hk1)
  have hk2 : ‖u1 - u0‖ ≠ 0 := fun hcc => hne (dist_eq_zero.mp
    (by rw [dist_comm u0 u1]; exact hcc))
  have hk2p : 0 < ‖u1 - u0‖ := lt_of_le_of_ne (norm_nonneg (u1 - u0)) (Ne.symm hk2)
  set k1 := ‖xx - u0‖ with hk1def
  set k2 := ‖u1 - u0‖ with hk2def
  have ha'n : ‖(k1)⁻¹ • (xx - u0)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk1p), inv_mul_cancel₀ hk1]
  have hb'n : ‖(k2)⁻¹ • (u1 - u0)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk2p), inv_mul_cancel₀ hk2]
  have hA1 : inner ℝ ((k1)⁻¹ • (xx - u0)) ((k1)⁻¹ • (xx - u0)) = 1 := by
    rw [real_inner_self_eq_norm_sq, ha'n]; norm_num
  have hB1 : inner ℝ ((k2)⁻¹ • (u1 - u0)) ((k2)⁻¹ • (u1 - u0)) = 1 := by
    rw [real_inner_self_eq_norm_sq, hb'n]; norm_num
  have hAb : inner ℝ ((k1)⁻¹ • (xx - u0)) ((k2)⁻¹ • (u1 - u0)) = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right, hcs]
    field_simp
  have hsub : ‖(k1)⁻¹ • (xx - u0) - (k2)⁻¹ • (u1 - u0)‖ = 0 := by
    have h2 : ‖(k1)⁻¹ • (xx - u0) - (k2)⁻¹ • (u1 - u0)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        hA1, hB1, real_inner_comm ((k1)⁻¹ • (xx - u0)) ((k2)⁻¹ • (u1 - u0)), hAb]
      ring
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  have hzero : (k1)⁻¹ • (xx - u0) - (k2)⁻¹ • (u1 - u0) = 0 := norm_eq_zero.mp hsub
  have he1 : (k1)⁻¹ • (xx - u0) = (k2)⁻¹ • (u1 - u0) := sub_eq_zero.mp hzero
  have hlin : k2 • (xx - u0) = k1 • (u1 - u0) := by
    have key := congrArg (fun z : V3 => (k2 * k1) • z) he1
    simp only [smul_smul] at key
    field_simp at key
    exact key
  obtain ⟨u, v, hu0, hv0, huv, hxuv⟩ :
      ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v = 1 ∧ u • a + v • b = xx := by
    have hseg : convexHull ℝ ({a, b} : Set V3) = segment ℝ a b := convexHull_pair a b
    rw [hseg] at hxx
    exact hxx
  have hE1 : k2 • xx = k1 • (u1 - u0) + k2 • u0 := by rw [← hlin]; module
  have hE2 : k2 • xx = (k2 * u) • a + (k2 * v) • b := by
    have hxx2 : xx = u • a + v • b := hxuv.symm
    rw [hxx2, smul_add, smul_smul, smul_smul]
  by_cases hv : v = 0
  · right
    have hu1 : u = 1 := by linarith
    have hvne : k2 * 1 ≠ 0 := mul_ne_zero hk2 (by norm_num : (1:ℝ) ≠ 0)
    have hkey : a = u0 + (k1 / (k2 * 1)) • (u1 - u0)
        + (-(k2 * 0) / (k2 * 1)) • (b - u0) := by
      have hscaled : (k2 * 1) • a = (k2 * 1) • (u0 + (k1 / (k2 * 1)) • (u1 - u0)
          + (-(k2 * 0) / (k2 * 1)) • (b - u0)) := by
        rw [mul_one, mul_zero, neg_zero, zero_div, zero_smul, add_zero, smul_add, smul_smul,
          mul_div_cancel₀ _ hk2, add_comm (k2 • u0) (k1 • (u1 - u0)), ← hE1, hE2,
          hu1, hv, mul_one, mul_zero, zero_smul, add_zero]
      exact smul_right_injective V3 hvne hscaled
    exact p23_mem_affineSpan_triple u0 u1 b a (k1 / (k2 * 1)) (-(k2 * 0) / (k2 * 1)) hkey
  · left
    have hvne : k2 * v ≠ 0 := mul_ne_zero hk2 hv
    have hv1 : k2 * v + k2 * u = k2 := by
      have h2 : k2 * v + k2 * u = k2 * (u + v) := by ring
      rw [h2, huv, mul_one]
    have hbexp : (k2 * v) • b = k1 • (u1 - u0) + k2 • u0 - (k2 * u) • a := by
      calc (k2 * v) • b = k2 • xx - (k2 * u) • a := by rw [hE2]; module
        _ = k1 • (u1 - u0) + k2 • u0 - (k2 * u) • a := by rw [hE1]
    have hkey : b = u0 + (k1 / (k2 * v)) • (u1 - u0)
        + ((k2 * u) / (k2 * v)) • (u0 - a) := by
      have hadd : (k2 * v) • u0 + (k2 * u) • u0 = k2 • u0 := by
        rw [← add_smul, hv1]
      have hscaled : (k2 * v) • b = (k2 * v) • (u0 + (k1 / (k2 * v)) • (u1 - u0)
          + ((k2 * u) / (k2 * v)) • (u0 - a)) := by
        simp only [smul_add, smul_smul, mul_div_cancel₀ _ hvne]
        rw [hbexp, smul_sub (k2 * u) u0 a]
        linear_combination (norm := module) -hadd
      exact smul_right_injective V3 hvne hscaled
    refine p23_mem_affineSpan_triple u0 u1 a b (k1 / (k2 * v)) (-(k2 * u) / (k2 * v)) ?_
    rw [hkey, smul_sub]
    module

/-- Generic B6 P3/P4 cosine `< 1` bound for any 4-vertex cell (`mcell 3` or `mcell 4`). -/
private theorem p23_hull4_f_lt_one {X Cst : Set V3} {u0 u1 a b : V3} (hne : u0 ≠ u1)
    (hspan : ∀ S : Set V3, u0 ∈ (affineSpan ℝ S : Set V3) → u1 ∈ (affineSpan ℝ S : Set V3) →
      a ∈ (affineSpan ℝ S : Set V3) → b ∈ (affineSpan ℝ S : Set V3) →
      X ⊆ (affineSpan ℝ S : Set V3))
    (hnn : ¬ nullSet (X ∩ Cst)) :
    inner ℝ (smallestAngleLine a b u0 u1 - u0) (u1 - u0) /
      (‖smallestAngleLine a b u0 u1 - u0‖ * ‖u1 - u0‖) < 1 := by
  have hu0K : u0 ∉ convexHull ℝ ({a, b} : Set V3) := p23_hull4_notIn_seg hspan hnn
  have hxmem : smallestAngleLine a b u0 u1 ∈ convexHull ℝ ({a, b} : Set V3) :=
    SMALLEST_ANGLE_IN_CONVEX_HULL a b u0 u1 (smallestAngleLine a b u0 u1) hne hu0K rfl
  have hxxne : smallestAngleLine a b u0 u1 ≠ u0 := fun hcc => hu0K (hcc ▸ hxmem)
  have hk1 : ‖smallestAngleLine a b u0 u1 - u0‖ ≠ 0 := fun hcc =>
    hxxne (sub_eq_zero.mp (norm_eq_zero.mp hcc))
  have hk2 : ‖u1 - u0‖ ≠ 0 := fun hcc => hne (sub_eq_zero.mp (norm_eq_zero.mp hcc)).symm
  have hk1p : 0 < ‖smallestAngleLine a b u0 u1 - u0‖ :=
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm hk1)
  have hk2p : 0 < ‖u1 - u0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hk2)
  have hle : inner ℝ (smallestAngleLine a b u0 u1 - u0) (u1 - u0)
      ≤ ‖smallestAngleLine a b u0 u1 - u0‖ * ‖u1 - u0‖ := by
    have h1 := norm_inner_le_norm (𝕜 := ℝ) (smallestAngleLine a b u0 u1 - u0) (u1 - u0)
    simp only [Real.norm_eq_abs] at h1
    linarith [le_abs_self (inner ℝ (smallestAngleLine a b u0 u1 - u0) (u1 - u0))]
  by_cases hcos : inner ℝ (smallestAngleLine a b u0 u1 - u0) (u1 - u0) /
      (‖smallestAngleLine a b u0 u1 - u0‖ * ‖u1 - u0‖) = 1
  · exfalso
    have hcs : inner ℝ (smallestAngleLine a b u0 u1 - u0) (u1 - u0)
        = ‖smallestAngleLine a b u0 u1 - u0‖ * ‖u1 - u0‖ := by
      field_simp at hcos; exact hcos
    obtain horr | horr := p23_collinear_core u0 u1 a b hne
      (smallestAngleLine a b u0 u1) hxmem hk1 hcs
    · exact hnn (measure_mono_null Set.inter_subset_left
        (p23_coplanar_affineSpan_null (p23_coplanar_triple u0 u1 a)
          (hspan _ (mem_affineSpan (k := ℝ) (by simp))
            (mem_affineSpan (k := ℝ) (by simp)) (mem_affineSpan (k := ℝ) (by simp)) horr)))
    · exact hnn (measure_mono_null Set.inter_subset_left
        (p23_coplanar_affineSpan_null (p23_coplanar_triple u0 u1 b)
          (hspan _ (mem_affineSpan (k := ℝ) (by simp))
            (mem_affineSpan (k := ℝ) (by simp)) horr (mem_affineSpan (k := ℝ) (by simp)))))
  · rw [div_lt_one (mul_pos hk1p hk2p)]
    have h2 := hcos
    field_simp at h2
    exact lt_of_le_of_ne hle (fun hcc => h2 (by rw [hcc]))

/-- Positive distance from a point to a closed 3-point affine plane not containing it. -/
private theorem p23_hull4_plane_dist_pos {X Cst : Set V3} {u0 u1 a b : V3}
    (hspan : ∀ S : Set V3, u0 ∈ (affineSpan ℝ S : Set V3) → u1 ∈ (affineSpan ℝ S : Set V3) →
      a ∈ (affineSpan ℝ S : Set V3) → b ∈ (affineSpan ℝ S : Set V3) →
      X ⊆ (affineSpan ℝ S : Set V3))
    (hnn : ¬ nullSet (X ∩ Cst)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ (affineSpan ℝ ({u1, a, b} : Set V3)), ε ≤ dist u0 z := by
  have hclosed : IsClosed (affineSpan ℝ ({u1, a, b} : Set V3) : Set V3) :=
    (AffineSubspace.isClosed_direction_iff _).mp (Submodule.closed_of_finiteDimensional (𝕜 := ℝ) _)
  have hnotin := p23_hull4_notIn_plane hspan hnn
  by_contra h0
  push_neg at h0
  have hmem : u0 ∈ closure (affineSpan ℝ ({u1, a, b} : Set V3)) := Metric.mem_closure_iff.mpr h0
  rw [hclosed.closure_eq] at hmem
  exact hnotin hmem

/-! ## GT-4 wave: the `grutoti_region` B5-B7 extreme-data export kit -/

private theorem p23_rconeGt_cos_lt {u0 u1 z : V3} {d : ℝ} (hne : u0 ≠ u1)
    (hmem : z ∈ rconeGt u0 u1 d) :
    d < inner ℝ (z - u0) (u1 - u0) / (‖z - u0‖ * ‖u1 - u0‖) := by
  simp only [rconeGt, Set.mem_setOf_eq] at hmem
  rw [← inner_eq_dot] at hmem
  have hdx : dist z u0 = ‖z - u0‖ := dist_eq_norm z u0
  have hdu : dist u1 u0 = ‖u1 - u0‖ := dist_eq_norm u1 u0
  rw [hdx, hdu] at hmem
  have hz0 : z ≠ u0 := by
    intro hcc
    rw [hcc] at hmem
    simp at hmem
  have hza : (0 : ℝ) < ‖z - u0‖ :=
    norm_pos_iff.mpr (fun hcc => hz0 (sub_eq_zero.mp hcc))
  have hdb : (0 : ℝ) < ‖u1 - u0‖ :=
    norm_pos_iff.mpr (fun hcc => hne (sub_eq_zero.mp hcc).symm)
  refine (lt_div_iff₀ (mul_pos hza hdb)).mpr ?_
  calc d * (‖z - u0‖ * ‖u1 - u0‖) = ‖z - u0‖ * ‖u1 - u0‖ * d := by ring
    _ < inner ℝ (z - u0) (u1 - u0) := hmem

/-- GT-4 (B6 P3/P4 cone core): a point of the cut-segment hull keeps a cosine
bounded by the smallest-angle cosine (`SMALLEST_ANGLE_LINE_PROPERTY`, bridged
from the `⬝ᵥ`/`norm` form to the `inner ℝ`/`‖·‖` form via `inner_eq_dot`). -/
private theorem p23_smallestAngle_cos {u0 u1 a b z : V3} (hne : u0 ≠ u1)
    (hu0K : u0 ∉ convexHull ℝ ({a, b} : Set V3))
    (hzmem : z ∈ convexHull ℝ ({a, b} : Set V3)) :
    inner ℝ (z - u0) (u1 - u0) / (‖z - u0‖ * ‖u1 - u0‖) ≤
      inner ℝ (smallestAngleLine a b u0 u1 - u0) (u1 - u0) /
        (‖smallestAngleLine a b u0 u1 - u0‖ * ‖u1 - u0‖) := by
  have hprop := SMALLEST_ANGLE_LINE_PROPERTY a b u0 u1
    (smallestAngleLine a b u0 u1) z hne hu0K rfl hzmem
  rw [inner_eq_dot, inner_eq_dot]
  exact hprop

/-- SF32/33 执行波（2026-10-10 用户四件合并批）装配私件：`p23_region_data`
的强化导出版——证明体逐字复制 `p23_region_data`（同一构造，c 与 d 保持相关），
结论在 `hl/√2 ≤ d` 之后多导出 region 见证 `c` 的两条锥数据（`rconeGt u0 u1 c ⊆
affGeAlt {u0} (voronoiList V [u0,u1])` 与 `rconeGt u0 u1 c ⊆ rconeGt u0 u1
(hl/√2)`，即 `p23_region_exists_c` 的后两支）。必要性：hcov 的 region 门
（SF32 (c) 方案一：`∃ c, c ≤ d ∧ 锥数据`）要求 `c ≤ d` 与锥数据**同一见证**；
`p23_region_data` 的冻结结论不导出其内部见证的锥数据，而 `p23_region_exists_c`
与 `p23_region_data` 两次独立 ∃-调用的见证互不相关（`c₀ ≤ d₁` 不可证），GRUTOTI
调用点无法由二者组合出该门——唯一单源是本件。不改动任何冻结签名
（`p23_region_data`/`grutoti_region` 原样保留；下波可考虑上游合并时去重）。 -/
theorem p23_region_data_full (V : Set V3) (u0 u1 : V3) (e : Set V3)
    (hs : saturated V) (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V)
    (hne : u0 ≠ u1) (hhl : hl [u0, u1] < Real.sqrt 2) (he : e = {u0, u1}) :
    ∃ c r d : ℝ, 0 < c ∧ c < 1 ∧ 0 < r ∧ r ≤ 1 ∧ 0 < d ∧ d < 1 ∧ c ≤ d ∧
      (∀ X : Set V3, X ∈ mcellSet V ∧ ¬nullSet (X ∩ grutotiConicCap u0 u1 r d) →
        ∃ k : ℕ, ∃ vl : List V3, 2 ≤ k ∧ barV V 3 vl ∧ X = mcell k V vl ∧
          truncateSimplex 1 vl = [u0, u1]) ∧
      hl [u0, u1] / Real.sqrt 2 ≤ d ∧
      (∀ x : V3, x ∈ rconeGt u0 u1 c → affGeAlt {u0} (voronoiList V [u0, u1]) x) ∧
      (∀ x : V3, x ∈ rconeGt u0 u1 c →
        x ∈ rconeGt u0 u1 (hl [u0, u1] / Real.sqrt 2)) ∧
      (∀ vl : List V3, barV V 3 vl → truncateSimplex 1 vl = [u0, u1] →
        ¬nullSet (mcell 3 V vl ∩ grutotiConicCap u0 u1 r d) →
        (∀ z ∈ (affineSpan ℝ {u1, elV vl 2, mxi V vl} : Set V3), r ≤ dist u0 z) ∧
        ∀ z ∈ convexHull ℝ ({elV vl 2, mxi V vl} : Set V3), z ∉ rconeGt u0 u1 d) ∧
      (∀ vl : List V3, barV V 3 vl → truncateSimplex 1 vl = [u0, u1] →
        ¬nullSet (mcell 4 V vl ∩ grutotiConicCap u0 u1 r d) →
        (∀ z ∈ (affineSpan ℝ {u1, elV vl 2, elV vl 3} : Set V3), r ≤ dist u0 z) ∧
        ∀ z ∈ convexHull ℝ ({elV vl 2, elV vl 3} : Set V3), z ∉ rconeGt u0 u1 d) := by
  obtain ⟨c, hc0, hc1, hcW, hcHl⟩ := p23_region_exists_c V u0 u1 hs hp hu0 hu1 hne hhl
  have hbar := grutoti_barV V u0 u1 hs hp hu0 hu1 hne hhl
  set C := (Metric.ball u0 1 ∩ rconeGt u0 u1 c : Set V3) with hCdef
  -- B5: the mcell cover over C (verbatim from grutoti_region)
  have hB5 : ∀ X : Set V3, X ∈ mcellSet V → ¬ nullSet (X ∩ C) →
      ∃ k vl, 2 ≤ k ∧ barV V 3 vl ∧ X = mcell k V vl ∧ truncateSimplex 1 vl = [u0, u1] :=
    p23_cover_C V u0 u1 hs hp hu0 hu1 hne c hcHl
      (p23_C_sub_rogers V u0 u1 hp hu0 hu1 hne hhl hs hbar c hcW)
  -- B6: the C-gated P3/P4 families; the suprema are KEPT (the frozen proof
  -- discards them with its ∃-witnesses)
  set famP3 : Set (List V3) := {vl | barV V 3 vl ∧ ¬ nullSet (mcell 3 V vl ∩ C) ∧
    truncateSimplex 1 vl = [u0, u1]} with hfamP3def
  have hfamP3sub : famP3 ⊆ p23Fam V u0 u1 := by
    intro vl hvl
    obtain ⟨hb, _, htr⟩ := hvl
    exact ⟨hb, htr⟩
  have hfamP3fin : famP3.Finite := (p23_family_finite V u0 u1 hp hs).subset hfamP3sub
  set f3 : List V3 → ℝ := fun ul =>
    inner ℝ (smallestAngleLine (elV ul 2) (mxi V ul) u0 u1 - u0) (u1 - u0) /
      (‖smallestAngleLine (elV ul 2) (mxi V ul) u0 u1 - u0‖ * ‖u1 - u0‖) with hf3def
  have hf3lt : ∀ ul ∈ famP3, f3 ul < 1 := by
    intro ul hul
    obtain ⟨hb, hnn, htr⟩ := hul
    exact p23_hull4_f_lt_one hne (p23_mcell3_sub_span hb htr) hnn
  obtain ⟨d1, hd1lt, hd1ub⟩ : ∃ d1 : ℝ, d1 < 1 ∧ ∀ ul ∈ famP3, f3 ul ≤ d1 := by
    by_cases hP3 : (f3 '' famP3) = ∅
    · refine ⟨c, hc1, ?_⟩
      rintro ul hul
      exact absurd (Set.mem_image_of_mem f3 hul) (by rw [hP3]; simp)
    · obtain ⟨m, hm, hmax⟩ := Set.exists_max_image (f3 '' famP3) id
        (hfamP3fin.image _) (Set.nonempty_iff_ne_empty.mpr hP3)
      rcases hm with ⟨ul0, hul0, rfl⟩
      exact ⟨f3 ul0, hf3lt ul0 hul0,
        fun ul hul => hmax (f3 ul) (Set.mem_image_of_mem f3 hul)⟩
  set famP4 : Set (List V3) := {vl | barV V 3 vl ∧ ¬ nullSet (mcell 4 V vl ∩ C) ∧
    truncateSimplex 1 vl = [u0, u1]} with hfamP4def
  have hfamP4sub : famP4 ⊆ p23Fam V u0 u1 := by
    intro vl hvl
    obtain ⟨hb, _, htr⟩ := hvl
    exact ⟨hb, htr⟩
  have hfamP4fin : famP4.Finite := (p23_family_finite V u0 u1 hp hs).subset hfamP4sub
  set f4 : List V3 → ℝ := fun ul =>
    inner ℝ (smallestAngleLine (elV ul 2) (elV ul 3) u0 u1 - u0) (u1 - u0) /
      (‖smallestAngleLine (elV ul 2) (elV ul 3) u0 u1 - u0‖ * ‖u1 - u0‖) with hf4def
  have hf4lt : ∀ ul ∈ famP4, f4 ul < 1 := by
    intro ul hul
    obtain ⟨hb, hnn, htr⟩ := hul
    exact p23_hull4_f_lt_one hne (p23_mcell4_sub_span hb htr) hnn
  obtain ⟨d2, hd2lt, hd2ub⟩ : ∃ d2 : ℝ, d2 < 1 ∧ ∀ ul ∈ famP4, f4 ul ≤ d2 := by
    by_cases hP4 : (f4 '' famP4) = ∅
    · refine ⟨c, hc1, ?_⟩
      rintro ul hul
      exact absurd (Set.mem_image_of_mem f4 hul) (by rw [hP4]; simp)
    · obtain ⟨m, hm, hmax⟩ := Set.exists_max_image (f4 '' famP4) id
        (hfamP4fin.image _) (Set.nonempty_iff_ne_empty.mpr hP4)
      rcases hm with ⟨ul0, hul0, rfl⟩
      exact ⟨f4 ul0, hf4lt ul0 hul0,
        fun ul hul => hmax (f4 ul) (Set.mem_image_of_mem f4 hul)⟩
  -- B6 P1/P2: the per-family plane-distance minima
  have hfamP3eps : ∀ ul : List V3, ∃ ε : ℝ, ul ∈ famP3 →
      0 < ε ∧ ∀ z ∈ (affineSpan ℝ ({u1, elV ul 2, mxi V ul} : Set V3)), ε ≤ dist u0 z := by
    intro ul
    by_cases hmem : ul ∈ famP3
    · obtain ⟨hb, hnn, htr⟩ := hmem
      obtain ⟨ε, hε0, hεle⟩ := p23_hull4_plane_dist_pos (p23_mcell3_sub_span hb htr) hnn
      exact ⟨ε, fun _ => ⟨hε0, hεle⟩⟩
    · exact ⟨1 / 2, fun hmem' => absurd hmem' hmem⟩
  obtain ⟨r3, hr3pos, hr3le⟩ : ∃ r3 : ℝ, 0 < r3 ∧
      ∀ ul ∈ famP3, ∀ z ∈ (affineSpan ℝ ({u1, elV ul 2, mxi V ul} : Set V3)),
        r3 ≤ dist u0 z := by
    by_cases hne3 : famP3 = ∅
    · refine ⟨1 / 2, by norm_num, ?_⟩
      intro ul hul z hz
      exact absurd hul (by rw [hne3]; simp)
    · choose ε hε using hfamP3eps
      obtain ⟨ul0, hul0⟩ := Set.nonempty_iff_ne_empty.mpr hne3
      obtain ⟨m, hm, hmin⟩ := Set.exists_min_image (ε '' famP3) id
        (hfamP3fin.image _) ⟨ε ul0, ul0, hul0, rfl⟩
      rcases hm with ⟨ul1, hul1, rfl⟩
      exact ⟨ε ul1, (hε ul1 hul1).1, fun ul hul z hz =>
        le_trans (hmin (ε ul) (Set.mem_image_of_mem ε hul)) ((hε ul hul).2 z hz)⟩
  have hfamP4eps : ∀ ul : List V3, ∃ ε : ℝ, ul ∈ famP4 →
      0 < ε ∧ ∀ z ∈ (affineSpan ℝ ({u1, elV ul 2, elV ul 3} : Set V3)), ε ≤ dist u0 z := by
    intro ul
    by_cases hmem : ul ∈ famP4
    · obtain ⟨hb, hnn, htr⟩ := hmem
      obtain ⟨ε, hε0, hεle⟩ := p23_hull4_plane_dist_pos (p23_mcell4_sub_span hb htr) hnn
      exact ⟨ε, fun _ => ⟨hε0, hεle⟩⟩
    · exact ⟨1 / 2, fun hmem' => absurd hmem' hmem⟩
  obtain ⟨r4, hr4pos, hr4le⟩ : ∃ r4 : ℝ, 0 < r4 ∧
      ∀ ul ∈ famP4, ∀ z ∈ (affineSpan ℝ ({u1, elV ul 2, elV ul 3} : Set V3)),
        r4 ≤ dist u0 z := by
    by_cases hne4 : famP4 = ∅
    · refine ⟨1 / 2, by norm_num, ?_⟩
      intro ul hul z hz
      exact absurd hul (by rw [hne4]; simp)
    · choose ε hε using hfamP4eps
      obtain ⟨ul0, hul0⟩ := Set.nonempty_iff_ne_empty.mpr hne4
      obtain ⟨m, hm, hmin⟩ := Set.exists_min_image (ε '' famP4) id
        (hfamP4fin.image _) ⟨ε ul0, ul0, hul0, rfl⟩
      rcases hm with ⟨ul1, hul1, rfl⟩
      exact ⟨ε ul1, (hε ul1 hul1).1, fun ul hul z hz =>
        le_trans (hmin (ε ul) (Set.mem_image_of_mem ε hul)) ((hε ul hul).2 z hz)⟩
  -- B7: assemble (DEVIATIONS: d folds in hl/√2; r is the (1/2, r3, r4) minimum)
  set d := max c (max (hl [u0, u1] / Real.sqrt 2) (max d1 d2)) with hddef
  have hdd1 : d1 ≤ d :=
    le_trans (le_max_left d1 d2) (le_trans (le_max_right (hl [u0, u1] / Real.sqrt 2)
      (max d1 d2)) (le_max_right c (max (hl [u0, u1] / Real.sqrt 2) (max d1 d2))))
  have hdd2 : d2 ≤ d :=
    le_trans (le_max_right d1 d2) (le_trans (le_max_right (hl [u0, u1] / Real.sqrt 2)
      (max d1 d2)) (le_max_right c (max (hl [u0, u1] / Real.sqrt 2) (max d1 d2))))
  have hhl1 : hl [u0, u1] / Real.sqrt 2 < 1 :=
    (div_lt_one (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))).mpr hhl
  have hdlt1 : d < 1 := max_lt hc1 (max_lt hhl1 (max_lt hd1lt hd2lt))
  have hrLt1 : min (1 / 2) (min r3 r4) < 1 :=
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hDC : grutotiConicCap u0 u1 (min (1 / 2) (min r3 r4)) d ⊆ C := by
    rw [grutotiConicCap, hCdef]
    intro z hz
    obtain ⟨hzball, hzr⟩ := hz
    refine ⟨?_, grutoti_rconeGt_subset u0 u1 c d (le_max_left _ _) hzr⟩
    exact Metric.mem_ball.mp (Metric.closedBall_subset_ball hrLt1 hzball)
  have hgateC : ∀ (k : ℕ) (vl : List V3),
      ¬ nullSet (mcell k V vl ∩ grutotiConicCap u0 u1 (min (1 / 2) (min r3 r4)) d) →
      ¬ nullSet (mcell k V vl ∩ C) := by
    intro k vl hnnD h0
    have hsub : mcell k V vl ∩ grutotiConicCap u0 u1 (min (1 / 2) (min r3 r4)) d ⊆
        mcell k V vl ∩ C := fun z hz => ⟨hz.1, hDC hz.2⟩
    exact hnnD (measure_mono_null hsub h0)
  refine ⟨c, min (1 / 2) (min r3 r4), d, hc0, hc1,
    lt_min (by norm_num : (0 : ℝ) < 1 / 2) (lt_min hr3pos hr4pos),
    le_trans (min_le_left _ _) (by norm_num : (1 : ℝ) / 2 ≤ 1),
    hc0.trans_le (le_max_left _ _), hdlt1, le_max_left _ _, ?_, ?_, hcW, hcHl, ?_, ?_⟩
  · -- the mcell cover, transported along D ⊆ C (verbatim from grutoti_region)
    rintro X ⟨hX, hn⟩
    have hsub : X ∩ grutotiConicCap u0 u1 (min (1 / 2) (min r3 r4)) d ⊆ X ∩ C :=
      fun z hz => ⟨hz.1, hDC hz.2⟩
    exact hB5 X hX (fun h0 => hn (measure_mono_null hsub h0))
  · -- hw1 (SF 项 28): hl/√2 enters d's maximum
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  · -- hw3 (SF 项 28): face data from the r3-minimum, cone data from the
    -- f3-supremum + SMALLEST_ANGLE_LINE_PROPERTY
    intro vl hb htr hnnD
    refine ⟨fun z hz => le_trans (min_le_right (1 / 2) (min r3 r4))
      (le_trans (min_le_left r3 r4)
        (hr3le vl ⟨hb, hgateC 3 vl hnnD, htr⟩ z hz)), ?_⟩
    intro z hzhull hzrcone
    have hu0K : u0 ∉ convexHull ℝ ({elV vl 2, mxi V vl} : Set V3) :=
      p23_hull4_notIn_seg (p23_mcell3_sub_span hb htr) hnnD
    have hprop := p23_smallestAngle_cos hne hu0K hzhull
    have hcos := p23_rconeGt_cos_lt hne hzrcone
    have hf3le : inner ℝ (smallestAngleLine (elV vl 2) (mxi V vl) u0 u1 - u0)
        (u1 - u0) / (‖smallestAngleLine (elV vl 2) (mxi V vl) u0 u1 - u0‖
          * ‖u1 - u0‖) ≤ d := le_trans (hd1ub vl ⟨hb, hgateC 3 vl hnnD, htr⟩) hdd1
    exact absurd (le_trans hprop hf3le) (not_le.mpr hcos)
  · -- hw4 (SF 项 28): same with the k = 4 family
    intro vl hb htr hnnD
    refine ⟨fun z hz => le_trans (min_le_right (1 / 2) (min r3 r4))
      (le_trans (min_le_right r3 r4)
        (hr4le vl ⟨hb, hgateC 4 vl hnnD, htr⟩ z hz)), ?_⟩
    intro z hzhull hzrcone
    have hu0K : u0 ∉ convexHull ℝ ({elV vl 2, elV vl 3} : Set V3) :=
      p23_hull4_notIn_seg (p23_mcell4_sub_span hb htr) hnnD
    have hprop := p23_smallestAngle_cos hne hu0K hzhull
    have hcos := p23_rconeGt_cos_lt hne hzrcone
    have hf4le : inner ℝ (smallestAngleLine (elV vl 2) (elV vl 3) u0 u1 - u0)
        (u1 - u0) / (‖smallestAngleLine (elV vl 2) (elV vl 3) u0 u1 - u0‖
          * ‖u1 - u0‖) ≤ d := le_trans (hd2ub vl ⟨hb, hgateC 4 vl hnnD, htr⟩) hdd2
    exact absurd (le_trans hprop hf4le) (not_le.mpr hcos)


end Kepler.Text
