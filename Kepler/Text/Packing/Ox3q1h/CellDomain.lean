/-
Kepler.Text.Packing.Ox3q1h.CellDomain — Modular `OXLZLEZ` / 3q1h cell-cluster layer.
-/
module

public import Kepler.Text.Packing.Ox3q1h.WedgePrep

@[expose] public section

/-!
# 4-Cell Domain Bounds and Quarter-Cell Estimates (`Kepler.Text.Packing.Ox3q1h.CellDomain`)

Establishes edge-length and circumradius domain bounds for non-null 4-cells around
a spine (`MCELL4_DOMAIN`, `radius_le_circumradius_all`), matches dihedral angles
with `azim_mcell` (`c_4_azim_mcell_dih_y`), and proves the quarter-cell `gg_mcell`
bounds (`GG_MCELL_QUARTER`, `GG_MCELL_BETA`, `GG_MCELL_NONBETA`, `real_model_gamma_qu`).
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Pointwise

private theorem p25rpi_mem4 (u0 u1 : V3) (f : ℕ → V3) (i : ℕ) (z : V3)
    (hz : z ∈ setOfList [u0, u1, f i, f (i + 1)]) :
    z = u0 ∨ z = u1 ∨ z = f i ∨ z = f (i + 1) := by
  simp only [setOfList, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil] at hz
  rcases hz with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact h.elim

private theorem p25rpi_sub4 (u0 u1 : V3) (f : ℕ → V3) (i : ℕ) (p q : V3)
    (hp4 : p = u0 ∨ p = u1 ∨ p = f i ∨ p = f (i + 1))
    (hq4 : q = u0 ∨ q = u1 ∨ q = f i ∨ q = f (i + 1)) :
    ({p, q} : Set V3) ⊆ setOfList [u0, u1, f i, f (i + 1)] := by
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · rcases hp4 with rfl | rfl | rfl | rfl <;> simp [setOfList]
  · rcases hq4 with rfl | rfl | rfl | rfl <;> simp [setOfList]

private theorem p25rpi_mem6 (V : Set V3) (u0 u1 : V3) (f : ℕ → V3) (i : ℕ)
    (hp : Packing V) (hs : saturated V)
    (hcc4 : ccCell V [u0, u1, f i] = mcell4 V [u0, u1, f i, f (i + 1)])
    (hnull : ¬ nullSet (ccCell V [u0, u1, f i]))
    (hbar4 : barV V 3 [u0, u1, f i, f (i + 1)])
    (p q : V3) (hp4 : p = u0 ∨ p = u1 ∨ p = f i ∨ p = f (i + 1))
    (hq4 : q = u0 ∨ q = u1 ∨ q = f i ∨ q = f (i + 1)) (hpq : p ≠ q) :
    (({p, q} : Set V3) ∈ criticalEdgeX V (ccCell V [u0, u1, f i]) ↔
      criticalEdgeY (dist p q)) := by
  have hnn4 : ¬ nullSet (mcell4 V [u0, u1, f i, f (i + 1)]) := by
    rw [← hcc4]
    exact hnull
  rw [critical_edgeX_critical_edge_y V (ccCell V [u0, u1, f i]) p q]
  refine ⟨fun h => h.2, fun hc => ⟨?_, hc⟩⟩
  rw [hcc4]
  exact (BumpP4.MCELL4_EDGE V [u0, u1, f i, f (i + 1)] p q hp hs hnn4 hbar4).mpr
    ⟨hpq, p25rpi_sub4 u0 u1 f i p q hp4 hq4⟩

private theorem p25rpi_wtcount6_core (B : Set (Set V3)) (u0 u1 : V3) (f : ℕ → V3)
    (i : ℕ) (hB : B.Finite)
    (hE0 : ({u0, u1} : Set V3) ∈ B ↔ criticalEdgeY (dist u0 u1))
    (hE1 : ({u0, f i} : Set V3) ∈ B ↔ criticalEdgeY (dist u0 (f i)))
    (hE2 : ({u0, f (i + 1)} : Set V3) ∈ B ↔ criticalEdgeY (dist u0 (f (i + 1))))
    (hE3 : ({u1, f i} : Set V3) ∈ B ↔ criticalEdgeY (dist u1 (f i)))
    (hE4 : ({u1, f (i + 1)} : Set V3) ∈ B ↔ criticalEdgeY (dist u1 (f (i + 1))))
    (hE5 : ({f i, f (i + 1)} : Set V3) ∈ B ↔ criticalEdgeY (dist (f i) (f (i + 1))))
    (h01 : u0 ≠ u1) (h02 : u0 ≠ f i) (h03 : u0 ≠ f (i + 1))
    (h13 : u1 ≠ f i) (h14 : u1 ≠ f (i + 1)) (h34 : f i ≠ f (i + 1)) :
    Set.ncard ((insert ({f i, f (i + 1)} : Set V3) (insert ({u1, f (i + 1)} : Set V3)
      (insert ({u1, f i} : Set V3) (insert ({u0, f (i + 1)} : Set V3)
        (insert ({u0, f i} : Set V3) (insert ({u0, u1} : Set V3)
          (∅ : Set (Set V3)))))))) ∩ B) =
      wtcount6Y (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) := by
  rw [CARD_INSERT_INTER ({f i, f (i + 1)} : Set V3)
    (insert ({u1, f (i + 1)} : Set V3) (insert ({u1, f i} : Set V3)
      (insert ({u0, f (i + 1)} : Set V3)
        (insert ({u0, f i} : Set V3) (insert ({u0, u1} : Set V3) (∅ : Set (Set V3))))))) B hB]
  rw [hE5]
  have n5 : ({f i, f (i + 1)} : Set V3) ∉ (insert ({u1, f (i + 1)} : Set V3)
      (insert ({u1, f i} : Set V3) (insert ({u0, f (i + 1)} : Set V3)
        (insert ({u0, f i} : Set V3) (insert ({u0, u1} : Set V3) (∅ : Set (Set V3))))))) := by
    simp [Set.pair_eq_pair_iff, ne_comm, eq_comm, h01, h02, h03, h13, h14, h34]
  simp only [n5, not_false_iff, and_true]
  rw [CARD_INSERT_INTER ({u1, f (i + 1)} : Set V3)
    (insert ({u1, f i} : Set V3) (insert ({u0, f (i + 1)} : Set V3)
      (insert ({u0, f i} : Set V3) (insert ({u0, u1} : Set V3) (∅ : Set (Set V3)))))) B hB]
  rw [hE4]
  have n4 : ({u1, f (i + 1)} : Set V3) ∉ (insert ({u1, f i} : Set V3)
      (insert ({u0, f (i + 1)} : Set V3)
        (insert ({u0, f i} : Set V3) (insert ({u0, u1} : Set V3) (∅ : Set (Set V3)))))) := by
    simp [Set.pair_eq_pair_iff, ne_comm, eq_comm, h01, h02, h03, h13, h14, h34]
  simp only [n4, not_false_iff, and_true]
  rw [CARD_INSERT_INTER ({u1, f i} : Set V3)
    (insert ({u0, f (i + 1)} : Set V3)
      (insert ({u0, f i} : Set V3) (insert ({u0, u1} : Set V3) (∅ : Set (Set V3))))) B hB]
  rw [hE3]
  have n3 : ({u1, f i} : Set V3) ∉ (insert ({u0, f (i + 1)} : Set V3)
      (insert ({u0, f i} : Set V3) (insert ({u0, u1} : Set V3) (∅ : Set (Set V3))))) := by
    simp [Set.pair_eq_pair_iff, ne_comm, eq_comm, h01, h02, h03, h13, h14, h34]
  simp only [n3, not_false_iff, and_true]
  rw [CARD_INSERT_INTER ({u0, f (i + 1)} : Set V3)
    (insert ({u0, f i} : Set V3) (insert ({u0, u1} : Set V3) (∅ : Set (Set V3)))) B hB]
  rw [hE2]
  have n2 : ({u0, f (i + 1)} : Set V3) ∉ (insert ({u0, f i} : Set V3)
      (insert ({u0, u1} : Set V3) (∅ : Set (Set V3)))) := by
    simp [Set.pair_eq_pair_iff, ne_comm, eq_comm, h01, h02, h03, h13, h14, h34]
  simp only [n2, not_false_iff, and_true]
  rw [CARD_INSERT_INTER ({u0, f i} : Set V3)
    (insert ({u0, u1} : Set V3) (∅ : Set (Set V3))) B hB]
  rw [hE1]
  have n1 : ({u0, f i} : Set V3) ∉ (insert ({u0, u1} : Set V3) (∅ : Set (Set V3))) := by
    simp [Set.pair_eq_pair_iff, ne_comm, eq_comm, h01, h02, h03, h13, h14, h34]
  simp only [n1, not_false_iff, and_true]
  rw [CARD_INSERT_INTER ({u0, u1} : Set V3) (∅ : Set (Set V3)) B hB]
  rw [hE0]
  have n0 : ({u0, u1} : Set V3) ∉ (∅ : Set (Set V3)) := by simp
  simp only [n0, not_false_iff, and_true]
  simp only [Set.empty_inter, Set.ncard_empty]
  unfold wtcount6Y wtcount3Y
  split_ifs <;> omega

theorem critical_weight_wtcount6_y (V : Set V3) (u0 u1 w0 : V3) (n : ℕ)
    (f : ℕ → V3) (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [u0, u1] w0 n f) (hnc : ¬ Collinear3 u0 u1 w0) (hn : 1 < n)
    (h4 : cc_4 V u0 u1 f i) (hcey : criticalEdgeY (dist u0 u1)) :
    criticalWeight V (ccCell V [u0, u1, f i]) =
      1 / (wtcount6Y (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))) := by
  obtain ⟨-, -, -, -, -, hcc4, -, -, hleafA, hleafB, hnull, hbar4⟩ :=
    CC_4_PROPS V u0 u1 w0 n f i hp hs hr hnc hn h4
  have hnn4 : ¬ nullSet (mcell4 V [u0, u1, f i, f (i + 1)]) := by
    rw [← hcc4]
    exact hnull

  have hdA := LEAF_DOMAIN V [u0, u1, f i] hs hp hleafA
  have hdB := LEAF_DOMAIN V [u0, u1, f (i + 1)] hs hp hleafB
  have eA0 : elV [u0, u1, f i] 0 = u0 := rfl
  have eA1 : elV [u0, u1, f i] 1 = u1 := rfl
  have eA2 : elV [u0, u1, f i] 2 = f i := rfl
  have eB0 : elV [u0, u1, f (i + 1)] 0 = u0 := rfl
  have eB1 : elV [u0, u1, f (i + 1)] 1 = u1 := rfl
  have eB2 : elV [u0, u1, f (i + 1)] 2 = f (i + 1) := rfl
  simp only [eA0, eA1, eA2] at hdA
  simp only [eB0, eB1, eB2] at hdB
  have hu01 : u0 ≠ u1 := by
    intro he
    have h2 := hdA.2.2.2.1
    rw [he] at h2
    rw [dist_self] at h2
    linarith
  have hu02 : u0 ≠ f i := by
    intro he
    have h2 := hdA.2.2.1
    rw [he] at h2
    rw [dist_self] at h2
    linarith
  have hu03 : u0 ≠ f (i + 1) := by
    intro he
    have h2 := hdB.2.2.1
    rw [he] at h2
    rw [dist_self] at h2
    linarith
  have hu13 : u1 ≠ f i := by
    intro he
    have h2 := hdA.2.1
    rw [he] at h2
    rw [dist_self] at h2
    linarith
  have hu14 : u1 ≠ f (i + 1) := by
    intro he
    have h2 := hdB.2.1
    rw [he] at h2
    rw [dist_self] at h2
    linarith
  have hu34 : f i ≠ f (i + 1) := LEAF_RANK_SUC_INJ V u0 u1 w0 n f i hp hs hr hnc hn

  have hE0 := p25rpi_mem6 V u0 u1 f i hp hs hcc4 hnull hbar4 u0 u1
    (Or.inl rfl) (Or.inr (Or.inl rfl)) hu01
  have hE1 := p25rpi_mem6 V u0 u1 f i hp hs hcc4 hnull hbar4 u0 (f i)
    (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) hu02
  have hE2 := p25rpi_mem6 V u0 u1 f i hp hs hcc4 hnull hbar4 u0 (f (i + 1))
    (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) hu03
  have hE3 := p25rpi_mem6 V u0 u1 f i hp hs hcc4 hnull hbar4 u1 (f i)
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) hu13
  have hE4 := p25rpi_mem6 V u0 u1 f i hp hs hcc4 hnull hbar4 u1 (f (i + 1))
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) hu14
  have hE5 := p25rpi_mem6 V u0 u1 f i hp hs hcc4 hnull hbar4 (f i) (f (i + 1))
    (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) hu34

  have hfin6 : Set.Finite (insert ({f i, f (i + 1)} : Set V3)
      (insert ({u1, f (i + 1)} : Set V3) (insert ({u1, f i} : Set V3)
        (insert ({u0, f (i + 1)} : Set V3) (insert ({u0, f i} : Set V3)
          (insert ({u0, u1} : Set V3) (∅ : Set (Set V3)))))))) := by simp
  have hsub6 : ∀ e ∈ criticalEdgeX V (ccCell V [u0, u1, f i]),
      e ∈ insert ({f i, f (i + 1)} : Set V3) (insert ({u1, f (i + 1)} : Set V3)
        (insert ({u1, f i} : Set V3) (insert ({u0, f (i + 1)} : Set V3)
          (insert ({u0, f i} : Set V3) (insert ({u0, u1} : Set V3)
            (∅ : Set (Set V3))))))) := by
    intro e he
    simp only [criticalEdgeX, Set.mem_setOf_eq] at he
    obtain ⟨p, q, rfl, hEd, -, -⟩ := he
    rw [hcc4, BumpP4.MCELL4_EDGE V [u0, u1, f i, f (i + 1)] p q hp hs hnn4 hbar4] at hEd
    obtain ⟨hpq, hsub⟩ := hEd
    have hp4 := p25rpi_mem4 u0 u1 f i p (hsub (by simp))
    have hq4 := p25rpi_mem4 u0 u1 f i q (hsub (by simp))
    rcases hp4 with rfl | rfl | rfl | rfl <;>
      rcases hq4 with rfl | rfl | rfl | rfl <;>
        first
          | (simp [Set.pair_eq_pair_iff, hu01, hu02, hu03, hu13, hu14, hu34]; done)
          | exact absurd rfl hpq
  have hBfin : (criticalEdgeX V (ccCell V [u0, u1, f i])).Finite :=
    hfin6.subset hsub6
  have heq : criticalEdgeX V (ccCell V [u0, u1, f i]) =
      insert ({f i, f (i + 1)} : Set V3) (insert ({u1, f (i + 1)} : Set V3)
        (insert ({u1, f i} : Set V3) (insert ({u0, f (i + 1)} : Set V3)
          (insert ({u0, f i} : Set V3) (insert ({u0, u1} : Set V3) ∅))))) ∩
        criticalEdgeX V (ccCell V [u0, u1, f i]) := by
    ext e
    exact ⟨fun he => ⟨hsub6 e he, he⟩, fun h => h.2⟩

  have hCW : criticalWeight V (ccCell V [u0, u1, f i]) =
      1 / ((criticalEdgeX V (ccCell V [u0, u1, f i])).ncard : ℝ) := rfl
  rw [hCW, heq]
  exact congrArg (fun x : ℕ => (1 : ℝ) / (x : ℝ))
    (p25rpi_wtcount6_core (criticalEdgeX V (ccCell V [u0, u1, f i])) u0 u1 f i hBfin
      hE0 hE1 hE2 hE3 hE4 hE5 hu01 hu02 hu03 hu13 hu14 hu34)

theorem c_4_azim_mcell_dih_y (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f)
    (h4 : cc_4 V u0 u1 f i) :
    azim_mcell V f u0 u1 i =
      dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) := by
  obtain ⟨hke, hhl4, hcvx, hncop, hwsub, hcc4, hcolA, hcolB, hleafA, hleafB, hnull,
    hbar4⟩ := CC_4_PROPS V u0 u1 w0 n f i hp hs hr hnc hn h4
  have hreu : azim_mcell V f u0 u1 i = azim u0 u1 (f i) (f (i + 1)) :=
    LEAF_RANK_REUHADY V [u0, u1] w0 n f i hn hp hs hsize hnc hr
  have hnn4 : ¬ nullSet (mcell4 V [u0, u1, f i, f (i + 1)]) := by
    rw [← hcc4]
    exact hnull
  have hsub4 : mcell4 V [u0, u1, f i, f (i + 1)] ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) := by
    rw [← hcc4]
    exact hwsub
  have hlt := MCELL4_AZIM_LT_PI V [u0, u1, f i, f (i + 1)] w0 n f i hp hs hr hbar4 hnc
    hn hnn4 hsub4
  rw [hreu, azim_dihv_same hcolA hcolB hlt]
  exact DIHV_EQ_DIH_Y_4PT_B u0 u1 (f i) (f (i + 1)) hcolA hcolB

theorem NOT_COPLANAR_IMP_CARD4_ALT (u0 u1 u2 u3 : V3)
    (hnc : ¬ Coplanar ({u0, u1, u2, u3} : Set V3)) :
    Set.ncard ({u0, u1, u2, u3} : Set V3) = 4 := by
  by_contra hcon
  push_neg at hcon

  have hdup : u0 = u1 ∨ u0 = u2 ∨ u0 = u3 ∨ u1 = u2 ∨ u1 = u3 ∨ u2 = u3 := by
    by_contra hall
    push_neg at hall
    apply hcon
    rw [Set.ncard_insert_of_notMem (show u0 ∉ ({u1, u2, u3} : Set V3) from by simp [hall.1,
      hall.2.1, hall.2.2.1]),
      Set.ncard_insert_of_notMem (show u1 ∉ ({u2, u3} : Set V3) from by simp [hall.2.2.2.1,
        hall.2.2.2.2.1]),
      Set.ncard_insert_of_notMem (show u2 ∉ ({u3} : Set V3) from by simp [hall.2.2.2.2.2]),
      Set.ncard_singleton]
  have mem3 : ∀ (t1 t2 t3 a : V3), a = t1 ∨ a = t2 ∨ a = t3 →
      a ∈ ({t1, t2, t3} : Set V3) := by
    intro t1 t2 t3 a hh
    rcases hh with hh | hh | hh
    · simp [hh]
    · simp [hh]
    · simp [hh]
  rcases hdup with h | h | h | h | h | h
  · exact hnc ⟨u0, u2, u3, fun a ha => SetLike.mem_coe.mpr (mem_affineSpan ℝ (by
      refine mem3 u0 u2 u3 a ?_
      rcases ha with ha | ha | ha | ha
      · exact Or.inl ha
      · exact Or.inl (ha.trans h.symm)
      · exact Or.inr (Or.inl ha)
      · exact Or.inr (Or.inr ha)))⟩
  · exact hnc ⟨u0, u1, u3, fun a ha => SetLike.mem_coe.mpr (mem_affineSpan ℝ (by
      refine mem3 u0 u1 u3 a ?_
      rcases ha with ha | ha | ha | ha
      · exact Or.inl ha
      · exact Or.inr (Or.inl ha)
      · exact Or.inl (ha.trans h.symm)
      · exact Or.inr (Or.inr ha)))⟩
  · exact hnc ⟨u0, u1, u2, fun a ha => SetLike.mem_coe.mpr (mem_affineSpan ℝ (by
      refine mem3 u0 u1 u2 a ?_
      rcases ha with ha | ha | ha | ha
      · exact Or.inl ha
      · exact Or.inr (Or.inl ha)
      · exact Or.inr (Or.inr ha)
      · exact Or.inl (ha.trans h.symm)))⟩
  · exact hnc ⟨u0, u2, u3, fun a ha => SetLike.mem_coe.mpr (mem_affineSpan ℝ (by
      refine mem3 u0 u2 u3 a ?_
      rcases ha with ha | ha | ha | ha
      · exact Or.inl ha
      · exact Or.inr (Or.inl (ha.trans h))
      · exact Or.inr (Or.inl ha)
      · exact Or.inr (Or.inr ha)))⟩
  · exact hnc ⟨u0, u1, u2, fun a ha => SetLike.mem_coe.mpr (mem_affineSpan ℝ (by
      refine mem3 u0 u1 u2 a ?_
      rcases ha with ha | ha | ha | ha
      · exact Or.inl ha
      · exact Or.inr (Or.inl ha)
      · exact Or.inr (Or.inr ha)
      · exact Or.inr (Or.inl (ha.trans h.symm))))⟩
  · exact hnc ⟨u0, u1, u2, fun a ha => SetLike.mem_coe.mpr (mem_affineSpan ℝ (by
      refine mem3 u0 u1 u2 a ?_
      rcases ha with ha | ha | ha | ha
      · exact Or.inl ha
      · exact Or.inr (Or.inl ha)
      · exact Or.inr (Or.inr ha)
      · exact Or.inr (Or.inr (ha.trans h.symm))))⟩

private theorem p25_mem_affSpan3 {a u v p : V3}
    (hp : (p - a : V3) ∈ Submodule.span ℝ ({u - a, v - a} : Set V3)) :
    p ∈ (affineSpan ℝ ({a, u, v} : Set V3) : Set V3) := by
  have hpv : (p : V3) = (p -ᵥ a) +ᵥ a := (vsub_vadd p a).symm
  rw [hpv]
  refine AffineSubspace.vadd_mem_of_mem_direction ?_ (mem_affineSpan ℝ (by simp))
  rw [direction_affineSpan,
    vectorSpan_eq_span_vsub_set_right ℝ (show (a : V3) ∈ ({a, u, v} : Set V3) from by simp)]
  have hsub : ({u - a, v - a} : Set V3) ⊆
      ((fun q : V3 => (q -ᵥ a)) '' ({a, u, v} : Set V3)) := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact ⟨u, by simp, rfl⟩
    · rcases Set.mem_singleton_iff.mp hz with rfl
      exact ⟨v, by simp, rfl⟩
  exact Submodule.span_mono hsub hp

theorem p25_affdep4_coplanar {a b c d : V3}
    (h : affineDependent ({a, b, c, d} : Set V3)) :
    Coplanar ({a, b, c, d} : Set V3) := by

  rcases eq_or_ne a b with hab | hab
  · have hset : ({a, b, c, d} : Set V3) = ({b, c, d} : Set V3) := by
      rw [hab]; ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]; exact coplanar_triple b c d
  rcases eq_or_ne a c with hac | hac
  · have hset : ({a, b, c, d} : Set V3) = ({b, c, d} : Set V3) := by
      rw [hac]; ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]; exact coplanar_triple b c d
  rcases eq_or_ne a d with had | had
  · have hset : ({a, b, c, d} : Set V3) = ({b, c, d} : Set V3) := by
      rw [had]; ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]; exact coplanar_triple b c d
  have hmem_a : (a : V3) ∈ ({a, b, c, d} : Set V3) := by simp
  have hdiff : (({a, b, c, d} : Set V3) \ {a}) = ({b, c, d} : Set V3) := by
    ext z
    by_cases hz : z = a
    · subst hz; simp [hab, hac, had]
    · simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, hz,
        not_false_iff]
      tauto
  have himg : ((fun p : V3 => (p -ᵥ a)) '' ({b, c, d} : Set V3))
      = ({b - a, c - a, d - a} : Set V3) := by
    rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    rfl
  rw [affineDependent,
    affineIndependent_set_iff_linearIndependent_vsub (k := ℝ) hmem_a, hdiff, himg] at h
  have h' : ¬ LinearIndepOn ℝ id ({b - a, c - a, d - a} : Set V3) := h
  by_cases hbb : (b - a : V3) ∈ Submodule.span ℝ ({c - a, d - a} : Set V3)
  · refine ⟨a, c, d, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with he | he | he | he
    · rw [he]; exact mem_affineSpan ℝ (by simp)
    · rw [he]; exact p25_mem_affSpan3 hbb
    · rw [he]; exact mem_affineSpan ℝ (by simp)
    · rw [he]; exact mem_affineSpan ℝ (by simp)
  · by_cases hcc : (c - a : V3) ∈ Submodule.span ℝ ({b - a, d - a} : Set V3)
    · refine ⟨a, b, d, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with he | he | he | he
      · rw [he]; exact mem_affineSpan ℝ (by simp)
      · rw [he]; exact mem_affineSpan ℝ (by simp)
      · rw [he]; exact p25_mem_affSpan3 hcc
      · rw [he]; exact mem_affineSpan ℝ (by simp)
    · by_cases hdd : (d - a : V3) ∈ Submodule.span ℝ ({b - a, c - a} : Set V3)
      · refine ⟨a, b, c, ?_⟩
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with he | he | he | he
        · rw [he]; exact mem_affineSpan ℝ (by simp)
        · rw [he]; exact mem_affineSpan ℝ (by simp)
        · rw [he]; exact mem_affineSpan ℝ (by simp)
        · rw [he]; exact p25_mem_affSpan3 hdd
      · exfalso
        have hda : d ≠ a := fun heq => hdd (by rw [heq]; simp)
        have hca : c ≠ a := fun heq => hcc (by rw [heq]; simp)
        have s1 : LinearIndepOn ℝ id ({d - a} : Set V3) :=
          LinearIndepOn.singleton (show (d - a : V3) ≠ 0 from sub_ne_zero.mpr hda)
        have s2 : LinearIndepOn ℝ id ({c - a, d - a} : Set V3) :=
          LinearIndepOn.id_insert (s := ({d - a} : Set V3)) s1
            (fun hm => hcc (Submodule.span_mono (Set.subset_insert _ _) hm))
        exact h' (LinearIndepOn.id_insert (s := ({c - a, d - a} : Set V3)) s2 hbb)

theorem radius_le_circumradius (u0 u1 u2 u3 : V3)
    (hnc : ¬ Coplanar ({u0, u1, u2, u3} : Set V3)) :
    dist u0 u1 ≤ 2 * radV {u0, u1, u2, u3} := by
  have haff : ¬ affineDependent ({u0, u1, u2, u3} : Set V3) :=
    fun hd => hnc (p25_affdep4_coplanar hd)
  have d0 := OAPVION2_concl ({u0, u1, u2, u3} : Set V3) haff u0 (by simp)
  have d1 := OAPVION2_concl ({u0, u1, u2, u3} : Set V3) haff u1 (by simp)
  have htri : dist u0 u1 ≤
      dist u0 (circumcenter ({u0, u1, u2, u3} : Set V3)) +
        dist (circumcenter ({u0, u1, u2, u3} : Set V3)) u1 :=
    dist_triangle _ _ _
  rw [dist_comm u0 (circumcenter ({u0, u1, u2, u3} : Set V3)), ← d0, ← d1] at htri
  linarith

theorem radius_le_circumradius_all (u0 u1 u2 u3 : V3)
    (hnc : ¬ Coplanar ({u0, u1, u2, u3} : Set V3)) :
    dist u0 u1 ≤ 2 * radV {u0, u1, u2, u3} ∧
      dist u0 u2 ≤ 2 * radV {u0, u1, u2, u3} ∧
      dist u0 u3 ≤ 2 * radV {u0, u1, u2, u3} ∧
      dist u1 u2 ≤ 2 * radV {u0, u1, u2, u3} ∧
      dist u1 u3 ≤ 2 * radV {u0, u1, u2, u3} ∧
      dist u2 u3 ≤ 2 * radV {u0, u1, u2, u3} := by
  have hperm : ∀ (p q r s : V3), ({p, q, r, s} : Set V3) = ({u0, u1, u2, u3} : Set V3) →
      dist p q ≤ 2 * radV ({u0, u1, u2, u3} : Set V3) := by
    intro p q r s he
    have hkey := radius_le_circumradius p q r s (by rw [he]; exact hnc)
    rw [he] at hkey
    exact hkey
  refine ⟨hperm u0 u1 u2 u3 rfl, hperm u0 u2 u1 u3 ?_, hperm u0 u3 u1 u2 ?_,
    hperm u1 u2 u0 u3 ?_, hperm u1 u3 u0 u2 ?_, hperm u2 u3 u0 u1 ?_⟩
  repeat' ext q
  repeat' simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  all_goals tauto

theorem MCELL4_DOMAIN (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f)
    (h4 : cc_4 V u0 u1 f i) :
    2 * hminus ≤ dist u0 u1 ∧ dist u0 u1 ≤ 2 * hplus ∧
      2 ≤ dist u0 (f i) ∧ dist u0 (f i) < 2 * Real.sqrt 2 ∧
      2 ≤ dist u0 (f (i + 1)) ∧ dist u0 (f (i + 1)) < 2 * Real.sqrt 2 ∧
      2 ≤ dist (f i) (f (i + 1)) ∧ dist (f i) (f (i + 1)) < 2 * Real.sqrt 2 ∧
      2 ≤ dist u1 (f i) ∧ dist u1 (f i) < 2 * Real.sqrt 2 ∧
      2 ≤ dist u1 (f (i + 1)) ∧ dist u1 (f (i + 1)) < 2 * Real.sqrt 2 ∧
      rad2YP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) < 2 ∧
      0 < deltaY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) := by
  obtain ⟨-, hhl4, -, hncop, -, hcc4, -, -, -, -, hnull4, hbar4⟩ :=
    CC_4_PROPS V u0 u1 w0 n f i hp hs hr hnc hn h4
  have hnn4 : ¬ nullSet (mcell4 V [u0, u1, f i, f (i + 1)]) := by
    rw [← hcc4]
    exact hnull4
  have hcard4 := NOT_COPLANAR_IMP_CARD4_ALT u0 u1 (f i) (f (i + 1)) hncop
  obtain ⟨hd01, hd02, hd03, hd12, hd13, hd23⟩ := p25m_card4_ne hcard4
  have hset4 : setOfList [u0, u1, f i, f (i + 1)]
      = ({u0, u1, f i, f (i + 1)} : Set V3) :=
    BARV3_SET_OF_LIST4 V [u0, u1, f i, f (i + 1)] hp hbar4
  have hsub : setOfList [u0, u1, f i, f (i + 1)] ⊆ V :=
    BARV_SUBSET V 3 [u0, u1, f i, f (i + 1)] hbar4
  have hinV : ∀ z : V3, z ∈ ({u0, u1, f i, f (i + 1)} : Set V3) → z ∈ V := by
    intro z hz
    rw [← hset4] at hz
    exact hsub hz
  have hge2 : ∀ p q : V3, p ∈ ({u0, u1, f i, f (i + 1)} : Set V3) →
      q ∈ ({u0, u1, f i, f (i + 1)} : Set V3) → p ≠ q → 2 ≤ dist p q := by
    intro p q hp1 hp2 hne
    exact hp.dist_ge_two (hinV _ hp1) (hinV _ hp2) hne
  have hrad : radV ({u0, u1, f i, f (i + 1)} : Set V3) < Real.sqrt 2 := by
    have hcv : hl [u0, u1, f i, f (i + 1)] < Real.sqrt 2 := hhl4
    unfold hl at hcv
    rw [hset4] at hcv
    exact hcv
  have haff : ¬ affineDependent ({u0, u1, f i, f (i + 1)} : Set V3) :=
    fun hd => hncop (p25_affdep4_coplanar hd)
  have hnn0 : 0 ≤ radV ({u0, u1, f i, f (i + 1)} : Set V3) := by
    rw [OAPVION2_concl ({u0, u1, f i, f (i + 1)} : Set V3) haff u0 (by simp)]
    exact dist_nonneg
  have h6 := radius_le_circumradius_all u0 u1 (f i) (f (i + 1)) hncop
  have hlt2 : ∀ x : ℝ, x ≤ 2 * radV ({u0, u1, f i, f (i + 1)} : Set V3) →
      x < 2 * Real.sqrt 2 := by
    intro x hx
    linarith [hrad]
  refine ⟨hcey.1, hcey.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hge2 u0 (f i) (by simp) (by simp) hd02
  · exact hlt2 _ h6.2.1
  · exact hge2 u0 (f (i + 1)) (by simp) (by simp) hd03
  · exact hlt2 _ h6.2.2.1
  · exact hge2 (f i) (f (i + 1)) (by simp) (by simp) hd23
  · exact hlt2 _ h6.2.2.2.2.2
  · exact hge2 u1 (f i) (by simp) (by simp) hd12
  · exact hlt2 _ h6.2.2.2.1
  · exact hge2 u1 (f (i + 1)) (by simp) (by simp) hd13
  · exact hlt2 _ h6.2.2.2.2.1
  · have hG := GDRQXLGv3 u0 u1 (f i) (f (i + 1)) hncop
    simp only [pow_two] at hG
    have hY : rad2YP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))
        = rad2XP25 (dist u0 u1 * dist u0 u1) (dist u0 (f i) * dist u0 (f i))
            (dist u0 (f (i + 1)) * dist u0 (f (i + 1)))
            (dist (f i) (f (i + 1)) * dist (f i) (f (i + 1)))
            (dist u1 (f (i + 1)) * dist u1 (f (i + 1)))
            (dist u1 (f i) * dist u1 (f i)) := rfl
    rw [hY, ← hG]
    have hmul1 : radV ({u0, u1, f i, f (i + 1)} : Set V3)
        * radV ({u0, u1, f i, f (i + 1)} : Set V3)
        ≤ radV ({u0, u1, f i, f (i + 1)} : Set V3) * Real.sqrt 2 :=
      mul_le_mul_of_nonneg_left (le_of_lt hrad) hnn0
    have hmul2 : radV ({u0, u1, f i, f (i + 1)} : Set V3) * Real.sqrt 2
        < Real.sqrt 2 * Real.sqrt 2 :=
      mul_lt_mul_of_pos_right hrad (by norm_num : (0:ℝ) < Real.sqrt 2)
    have hsqrt : Real.sqrt 2 * Real.sqrt 2 = 2 :=
      Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)
    linarith
  · exact (coplanar_delta_y u0 u1 (f i) (f (i + 1))).mp hncop

theorem real_model_azim_c4 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, cc_4 V u0 u1 f i → azim_mcell V f u0 u1 i < 2.8 := by
  intro i h4
  have hdih := c_4_azim_mcell_dih_y V u0 u1 w0 n f i hn hp hs hsize h0 h1 hper hnc hcey
    hr h4
  have hbox := MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr
    h4
  have hbank := proj_bank_BIXPCGW6652007036a2 hnl
  have hs8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    have h42 : (8:ℝ) = 4 * 2 := by norm_num
    have hge : (0:ℝ) ≤ 4 := by norm_num
    rw [h42, Real.sqrt_mul hge]
    norm_num
  have hle8 : ∀ q : ℝ, q < 2 * Real.sqrt 2 → q ≤ Real.sqrt 8 := by
    intro q hq
    rw [hs8]
    exact le_of_lt hq
  rw [hdih]
  refine hbank _ _ _ _ _ _ hbox.1 hbox.2.1 hbox.2.2.1 (hle8 _ hbox.2.2.2.1)
    hbox.2.2.2.2.1 (hle8 _ hbox.2.2.2.2.2.1) hbox.2.2.2.2.2.2.1
    (hle8 _ hbox.2.2.2.2.2.2.2.1) hbox.2.2.2.2.2.2.2.2.2.2.1
    (hle8 _ hbox.2.2.2.2.2.2.2.2.2.2.2.1) hbox.2.2.2.2.2.2.2.2.1
    (hle8 _ hbox.2.2.2.2.2.2.2.2.2.1)

theorem gammaX_gamma4fgcy_ALT (V : Set V3) (X : Set V3) (u0 u1 u2 u3 : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3])
    (hX : X = mcell4 V [u0, u1, u2, u3]) (hn : ¬ nullSet X) :
    gammaX V X lmfun =
      gamma4fgcyP25 (dist u0 u1) (dist u0 u2) (dist u0 u3) (dist u2 u3)
        (dist u1 u3) (dist u1 u2) lmfun := by

  have h := gammaX_gamm4fgcy (V := V) (X := X) (ul := [u0, u1, u2, u3]) (u0 := u0)
    (u1 := u1) (u2 := u2) (u3 := u3) (i := 4)
    (y1 := dist u0 u1) (y2 := dist u0 u2) (y3 := dist u0 u3) (y4 := dist u2 u3)
    (y5 := dist u1 u3) (y6 := dist u1 u2) hs hp hb (by omega) hX hn (hul := rfl)
    (hy1 := rfl) (hy2 := rfl) (hy3 := rfl) (hy4 := rfl) (hy5 := rfl) (hy6 := rfl)
  exact h.2

theorem GG_MCELL_QUARTER (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (h4 : cc_4 V u0 u1 f i)
    (hd1 : dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus)
    (hd2 : dist u0 (f (i + 1)) < 2 * hminus) (hd3 : dist u1 (f (i + 1)) < 2 * hminus)
    (hd4 : dist (f i) (f (i + 1)) < 2 * hminus)
    (hr : leaf_rank V [u0, u1] w0 n f) :
    gg_mcell V f u0 u1 i =
      gamma4fgcyP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun := by

  have hl' : leaf V [u0, u1, f i] := LEAF_RANK_LEAF V u0 u1 w0 n f i hr
  have hcc := cc_4_cc_cell V u0 u1 w0 n f i hp hs hper hl' hr hnc hn h4
  obtain ⟨hke, hhl4, hcvx, hncop, hwsub, hcc4, hcolA, hcolB, hleafA, hleafB, hnull,
    hbar4⟩ := CC_4_PROPS V u0 u1 w0 n f i hp hs hr hnc hn h4
  have hcey' : criticalEdgeY (dist (f i) (f (i + 1))) → False := fun hc =>
    absurd hd4 (not_lt.mpr hc.1)
  have hnc2 : ¬ criticalEdgeY (dist u0 (f i)) := fun hc =>
    absurd hd1.1 (not_lt.mpr hc.1)
  have hnc3 : ¬ criticalEdgeY (dist u0 (f (i + 1))) := fun hc =>
    absurd hd2 (not_lt.mpr hc.1)
  have hnc5 : ¬ criticalEdgeY (dist u1 (f (i + 1))) := fun hc =>
    absurd hd3 (not_lt.mpr hc.1)
  have hnc6 : ¬ criticalEdgeY (dist u1 (f i)) := fun hc =>
    absurd hd1.2 (not_lt.mpr hc.1)
  have hwt : wtcount6Y (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
      (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) = 1 := by
    unfold wtcount6Y wtcount3Y
    rw [if_pos hcey, if_neg hnc2, if_neg hnc3, if_neg hcey', if_neg hnc5, if_neg hnc6]
  have hnot0 : ¬ (criticalEdgeY (dist u0 u1) ∧
      criticalEdgeY (dist (f i) (f (i + 1))) ∧
      dist u0 (f i) < 2 * hminus ∧ dist u0 (f (i + 1)) < 2 * hminus ∧
      dist u1 (f i) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus) :=
    fun hc => hcey' hc.2.1
  have hwb := CC_4_BETA_BUMP_0 V u0 u1 w0 n f i hp hs hr hnc hn h4 hnot0
  have hgw := critical_weight_wtcount6_y V u0 u1 w0 n f i hp hs hr hnc hn h4 hcey
  have hgam := gammaX_gamma4fgcy_ALT V (ccCell V [u0, u1, f i]) u0 u1 (f i) (f (i + 1))
    hs hp hbar4 hcc4 hnull
  rw [hcc, hgw, hwt, hwb, hgam]
  all_goals norm_num

theorem GG_MCELL_BETA (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (h4 : cc_4 V u0 u1 f i)
    (hd1 : dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus)
    (hd2 : dist u0 (f (i + 1)) < 2 * hminus) (hd3 : dist u1 (f (i + 1)) < 2 * hminus)
    (hcey' : criticalEdgeY (dist (f i) (f (i + 1))))
    (hr : leaf_rank V [u0, u1] w0 n f) :
    gg_mcell V f u0 u1 i =
      gamma4fgcyP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun / 2 +
        bump (dist u0 u1 / 2) - bump (dist (f i) (f (i + 1)) / 2) := by

  have hl' : leaf V [u0, u1, f i] := LEAF_RANK_LEAF V u0 u1 w0 n f i hr
  obtain ⟨hke, hhl4, hcvx, hncop, hwsub, hcc4, hcolA, hcolB, hleafA, hleafB, hnull,
    hbar4⟩ := CC_4_PROPS V u0 u1 w0 n f i hp hs hr hnc hn h4
  have hn2 : ¬ criticalEdgeY (dist u0 (f i)) := fun hc => absurd hd1.1 (not_lt.mpr hc.1)
  have hn3 : ¬ criticalEdgeY (dist u0 (f (i + 1))) := fun hc => absurd hd2 (not_lt.mpr hc.1)
  have hn5 : ¬ criticalEdgeY (dist u1 (f (i + 1))) := fun hc => absurd hd3 (not_lt.mpr hc.1)
  have hn6 : ¬ criticalEdgeY (dist u1 (f i)) := fun hc => absurd hd1.2 (not_lt.mpr hc.1)
  have hwb : betaBumpV1 V {u0, u1} (ccCell V [u0, u1, f i]) =
      bump (dist u0 u1 / 2) - bump (dist (f i) (f (i + 1)) / 2) := by
    rw [p25w3_betaBumpV1_cc4 V u0 u1 w0 n f i hp hs hr hnc hn h4]
    exact if_pos ⟨hcey, hcey', hd1.1, hd2, hd1.2, hd3⟩
  have hwt : wtcount6Y (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
      (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) = 2 := by
    unfold wtcount6Y wtcount3Y
    rw [if_pos hcey, if_neg hn2, if_neg hn3, if_pos hcey', if_neg hn5, if_neg hn6]
  rw [cc_4_cc_cell V u0 u1 w0 n f i hp hs hper hl' hr hnc hn h4,
    critical_weight_wtcount6_y V u0 u1 w0 n f i hp hs hr hnc hn h4 hcey,
    gammaX_gamma4fgcy_ALT V (ccCell V [u0, u1, f i]) u0 u1 (f i) (f (i + 1)) hs hp hbar4
      hcc4 hnull, hwb, hwt]
  ring

theorem GG_MCELL_NONBETA (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (h4 : cc_4 V u0 u1 f i)
    (hnot : ¬ ((dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
      dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
      criticalEdgeY (dist (f i) (f (i + 1)))))
    (hr : leaf_rank V [u0, u1] w0 n f) :
    gg_mcell V f u0 u1 i =
      gamma4fgcyP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun /
        (wtcount6Y (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))) := by

  have hl' : leaf V [u0, u1, f i] := LEAF_RANK_LEAF V u0 u1 w0 n f i hr
  obtain ⟨hke, hhl4, hcvx, hncop, hwsub, hcc4, hcolA, hcolB, hleafA, hleafB, hnull,
    hbar4⟩ := CC_4_PROPS V u0 u1 w0 n f i hp hs hr hnc hn h4
  have hwb : betaBumpV1 V {u0, u1} (ccCell V [u0, u1, f i]) = 0 := by
    rw [p25w3_betaBumpV1_cc4 V u0 u1 w0 n f i hp hs hr hnc hn h4]
    rw [if_neg (by
      intro hc
      obtain ⟨-, h2, h3, h4', h5, h6⟩ := hc
      exact hnot ⟨⟨h3, h5⟩, h4', h6, h2⟩)]
  rw [cc_4_cc_cell V u0 u1 w0 n f i hp hs hper hl' hr hnc hn h4,
    critical_weight_wtcount6_y V u0 u1 w0 n f i hp hs hr hnc hn h4 hcey,
    gammaX_gamma4fgcy_ALT V (ccCell V [u0, u1, f i]) u0 u1 (f i) (f (i + 1)) hs hp hbar4
      hcc4 hnull, hwb]
  ring

theorem GG_MCELL_GENERAL (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (h4 : cc_4 V u0 u1 f i)
    (hr : leaf_rank V [u0, u1] w0 n f) :
    gg_mcell V f u0 u1 i =
      gamma4fgcyP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun /
        (wtcount6Y (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))) +
        beta_bumpA_yP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) := by

  by_cases hfull : criticalEdgeY (dist u0 u1) ∧
      criticalEdgeY (dist (f i) (f (i + 1))) ∧
      dist u0 (f i) < 2 * hminus ∧ dist u0 (f (i + 1)) < 2 * hminus ∧
      dist u1 (f i) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus
  ·
    obtain ⟨hc1, hc4, hd02, hd03, hd16, hd15⟩ := hfull
    have hl' : leaf V [u0, u1, f i] := LEAF_RANK_LEAF V u0 u1 w0 n f i hr

    have hn2 : ¬ criticalEdgeY (dist u0 (f i)) :=
      fun hc => absurd hd02 (not_lt.mpr hc.1)
    have hn3 : ¬ criticalEdgeY (dist u0 (f (i + 1))) :=
      fun hc => absurd hd03 (not_lt.mpr hc.1)
    have hn5 : ¬ criticalEdgeY (dist u1 (f (i + 1))) :=
      fun hc => absurd hd15 (not_lt.mpr hc.1)
    have hn6 : ¬ criticalEdgeY (dist u1 (f i)) :=
      fun hc => absurd hd16 (not_lt.mpr hc.1)

    have hwt : wtcount6Y (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) = 2 := by
      unfold wtcount6Y wtcount3Y
      rw [if_pos hc1, if_neg hn2, if_neg hn3, if_pos hc4, if_neg hn5, if_neg hn6]

    have hb : beta_bumpA_yP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))
        = bump (dist u0 u1 / 2) - bump (dist (f i) (f (i + 1)) / 2) := by
      simp only [beta_bumpA_yP25]
      rw [if_pos hc1, if_pos hd02, if_pos hd03, if_pos hc4, if_pos hd15, if_pos hd16]
      ring

    rw [GG_MCELL_BETA V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4
      ⟨hd02, hd16⟩ hd03 hd15 hc4 hr, hwt, hb]
    ring
  ·
    have hl' : leaf V [u0, u1, f i] := LEAF_RANK_LEAF V u0 u1 w0 n f i hr

    have h5 : ¬ ((dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
        dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
        criticalEdgeY (dist (f i) (f (i + 1)))) := fun hc =>
      hfull ⟨hcey, hc.2.2.2, hc.1.1, hc.2.1, hc.1.2, hc.2.2.1⟩
    rw [GG_MCELL_NONBETA V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4
      h5 hr]

    have hb0 : beta_bumpA_yP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) = 0 := by

      simp only [beta_bumpA_yP25]
      by_cases e1 : criticalEdgeY (dist u0 u1)
      · rw [if_pos e1]
        by_cases e2 : dist u0 (f i) < 2 * hminus
        · rw [if_pos e2]
          by_cases e3 : dist u0 (f (i + 1)) < 2 * hminus
          · rw [if_pos e3]
            by_cases e4 : criticalEdgeY (dist (f i) (f (i + 1)))
            · rw [if_pos e4]
              by_cases e5 : dist u1 (f (i + 1)) < 2 * hminus
              · rw [if_pos e5]
                by_cases e6 : dist u1 (f i) < 2 * hminus
                · rw [if_pos e6]
                  exact absurd ⟨e1, e4, e2, e3, e6, e5⟩ hfull
                · rw [if_neg e6]; ring
              · rw [if_neg e5]; ring
            · rw [if_neg e4]; ring
          · rw [if_neg e3]; ring
        · rw [if_neg e2]; ring
      · rw [if_neg e1]; ring
    rw [hb0]
    ring

theorem real_model_gamma_qu (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, cc_4 V u0 u1 f i →
      (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
        dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
        dist (f i) (f (i + 1)) < 2 * hminus →
      -0.0057 ≤ gg_mcell V f u0 u1 i := by

  intro i h4 hsmall
  obtain ⟨⟨hd02, hd12⟩, hd03, hd13, hd23⟩ := hsmall
  have hgg := GG_MCELL_QUARTER V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4
    ⟨hd02, hd12⟩ hd03 hd13 hd23 hr
  obtain ⟨hlo1, hhi1, hd02lo, -, hd03lo, -, hd23lo, -, hd12lo, -, hd13lo, -, -, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  have hbank := proj_bank_BIXPCGW9455898160 hnl (dist u0 u1) (dist u0 (f i))
    (dist u0 (f (i + 1))) (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))
    hlo1 hhi1 hd02lo (le_of_lt hd02) hd03lo (le_of_lt hd03) hd23lo (le_of_lt hd23)
    hd13lo (le_of_lt hd13) hd12lo (le_of_lt hd12)
  have hgam : gamma4fgcyP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
      (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun
      = gamma4fgcy (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun := rfl
  rw [hgg, hgam]
  linarith

theorem ETA_Y_POS_LE_ALT (u0 u1 u2 : V3) :
    0 ≤ eta_y (dist u0 u1) (dist u0 u2) (dist u1 u2) := by

  have hform : eta_y (dist u0 u1) (dist u0 u2) (dist u1 u2)
      = Real.sqrt (dist u0 u1 * dist u0 u1 * (dist u0 u2 * dist u0 u2)
          * (dist u1 u2 * dist u1 u2)
        / upsX (dist u0 u1 * dist u0 u1) (dist u0 u2 * dist u0 u2)
          (dist u1 u2 * dist u1 u2)) := rfl
  rw [hform]
  exact Real.sqrt_nonneg _

theorem ETA_Y_LEMMA (u0 u1 u2 : V3) (r : ℝ) (hnc : ¬ Collinear3 u0 u1 u2)
    (hr : 0 < r) (hrl : r ≤ hl [u0, u1, u2]) :
    r ^ 2 ≤ eta_y (dist u0 u1) (dist u0 u2) (dist u1 u2) ^ 2 := by
  have hset : setOfList [u0, u1, u2] = ({u0, u1, u2} : Set V3) := by
    ext x; simp [setOfList]
  have hrl' : r ≤ radV (setOfList [u0, u1, u2]) := hrl
  rw [hset] at hrl'
  rw [← RADV_ETAY u0 u1 u2 hnc]
  have hnn : 0 ≤ radV ({u0, u1, u2} : Set V3) := by
    rw [RADV_ETAY u0 u1 u2 hnc]
    exact ETA_Y_POS_LE_ALT u0 u1 u2
  exact (sq_le_sq₀ (le_of_lt hr) hnn).mpr hrl'

theorem ETA_Y_LEMMA_ALT (u0 u1 u2 : V3) (r : ℝ) (hnc : ¬ Collinear3 u0 u1 u2)
    (hrl : hl [u0, u1, u2] ≤ r) :
    eta_y (dist u0 u1) (dist u0 u2) (dist u1 u2) ^ 2 ≤ r ^ 2 := by
  have hset : setOfList [u0, u1, u2] = ({u0, u1, u2} : Set V3) := by
    ext x; simp [setOfList]
  have hrl' : radV (setOfList [u0, u1, u2]) ≤ r := hrl
  rw [hset] at hrl'
  rw [← RADV_ETAY u0 u1 u2 hnc]
  have hnn : 0 ≤ radV ({u0, u1, u2} : Set V3) := by
    rw [RADV_ETAY u0 u1 u2 hnc]
    exact ETA_Y_POS_LE_ALT u0 u1 u2
  have hr0 : (0 : ℝ) ≤ r := le_trans hnn hrl'
  exact (sq_le_sq₀ hnn hr0).mpr hrl'

theorem real_model_fhbv2 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, (cc_4 V u0 u1 f i ∧
          (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
          dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
          dist (f i) (f (i + 1)) < 2 * hminus) ∧
        ¬ (hl [u0, u1, f (i + 1)] < 1.34) →
      0.0057 ≤ gg_mcell V f u0 u1 i := by

  intro i hcase
  obtain ⟨⟨h4, ⟨hd02, hd12⟩, hd03, hd13, hd23⟩, heta⟩ := hcase

  have hgg := GG_MCELL_QUARTER V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4
    ⟨hd02, hd12⟩ hd03 hd13 hd23 hr

  have hbox := MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  have hbank := proj_bank_FHBVYXZv2a hnl

  obtain ⟨hke, hhl4, hcvx, hncop, hwsub, hcc4, hcolA, hcolB, hleafA, hleafB, hnull,
    hbar4⟩ := CC_4_PROPS V u0 u1 w0 n f i hp hs hr hnc hn h4
  have hsetl : setOfList [u0, u1, f (i + 1)] = ({u0, u1, f (i + 1)} : Set V3) := by
    ext q; simp [setOfList]
  have hhlE : hl [u0, u1, f (i + 1)]
      = eta_y (dist u0 u1) (dist u0 (f (i + 1))) (dist u1 (f (i + 1))) := by
    unfold hl
    rw [hsetl, RADV_ETAY u0 u1 (f (i + 1)) hcolB]
  have hETAge : (1.34 : ℝ) ≤ eta_y (dist u0 u1) (dist u0 (f (i + 1)))
      (dist u1 (f (i + 1))) := by
    rw [← hhlE]
    exact le_of_not_gt heta

  have hgamma : (0.0057 : ℝ) < gamma4fgcyP25 (dist u0 u1) (dist u0 (f i))
      (dist u0 (f (i + 1))) (dist (f i) (f (i + 1))) (dist u1 (f (i + 1)))
      (dist u1 (f i)) lmfun := by
    rcases hbank (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))
        hbox.1 hbox.2.1 hbox.2.2.1 (le_of_lt hd02) hbox.2.2.2.2.1 (le_of_lt hd03)
        hbox.2.2.2.2.2.2.1 (le_of_lt hd23) hbox.2.2.2.2.2.2.2.2.2.2.1 (le_of_lt hd13)
        hbox.2.2.2.2.2.2.2.2.1 (le_of_lt hd12) with hdisj | hdisj | hdisj
    · exact hdisj
    · exact absurd hdisj (by

        have h2 : yOfX rad2X (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
            (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))
            = rad2YP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
              (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) := rfl
        rw [h2] at hdisj
        exact absurd hdisj (not_lt.mpr (le_of_lt hbox.2.2.2.2.2.2.2.2.2.2.2.2.1)))
    · exact absurd hdisj (not_lt.mpr
        ((sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1.34)
            (ETA_Y_POS_LE_ALT _ _ _)).mpr hETAge))

  have hgam : gamma4fgcyP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
      (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun
      = gamma4fgcy (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun := rfl
  rw [hgg, hgam]
  linarith

theorem p25w4_deltaX_sym23 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 = deltaX x1 x3 x2 x4 x6 x5 := by
  unfold deltaX; ring

private theorem p25w4_deltaX4_sym23 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX4 x1 x2 x3 x4 x5 x6 = deltaX4 x1 x3 x2 x4 x6 x5 := by
  unfold deltaX4; ring

theorem p25w4_dihY_sym23 (a b c d e g : ℝ) :
    dihY a b c d e g = dihY a c b d g e := by
  show dihXf (a * a) (b * b) (c * c) (d * d) (e * e) (g * g)
    = dihXf (a * a) (c * c) (b * b) (d * d) (g * g) (e * e)
  unfold dihXf
  rw [p25w4_deltaX_sym23 (a * a) (b * b) (c * c) (d * d) (e * e) (g * g),
    p25w4_deltaX4_sym23 (a * a) (b * b) (c * c) (d * d) (e * e) (g * g)]

theorem p25w4_deltaX_sym26 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 = deltaX x1 x6 x5 x4 x3 x2 := by
  unfold deltaX; ring

private theorem p25w4_deltaX4_sym26 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX4 x1 x2 x3 x4 x5 x6 = deltaX4 x1 x6 x5 x4 x3 x2 := by
  unfold deltaX4; ring

theorem p25w4_dihY_sym26 (a b c d e g : ℝ) :
    dihY a b c d e g = dihY a g e d c b := by
  show dihXf (a * a) (b * b) (c * c) (d * d) (e * e) (g * g)
    = dihXf (a * a) (g * g) (e * e) (d * d) (c * c) (b * b)
  unfold dihXf
  rw [p25w4_deltaX_sym26 (a * a) (b * b) (c * c) (d * d) (e * e) (g * g),
    p25w4_deltaX4_sym26 (a * a) (b * b) (c * c) (d * d) (e * e) (g * g)]

private theorem p25w4_rhoX_sym23 (x1 x2 x3 x4 x5 x6 : ℝ) :
    rhoX x1 x2 x3 x4 x5 x6 = rhoX x1 x3 x2 x4 x6 x5 := by
  unfold rhoX; ring

theorem p25w4_rad2YP25_sym23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    rad2YP25 y1 y2 y3 y4 y5 y6 = rad2YP25 y1 y3 y2 y4 y6 y5 := by
  unfold rad2YP25 rad2XP25 rad2X
  rw [p25w4_rhoX_sym23 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6),
    p25w4_deltaX_sym23 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)]

private theorem p25w4_volY_sym23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    volY y1 y2 y3 y4 y5 y6 = volY y1 y3 y2 y4 y6 y5 := by
  unfold volY volXf
  rw [p25w4_deltaX_sym23 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)]

theorem p25w4_gamma4fgcy_sym23 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcyP25 y1 y2 y3 y4 y5 y6 f = gamma4fgcyP25 y1 y3 y2 y4 y6 y5 f := by
  unfold gamma4fgcyP25 vol4fP25
  rw [p25w4_volY_sym23 y1 y2 y3 y4 y5 y6]
  unfold solY
  simp only [p25w4_dihY_sym23, p25w4_dihY_sym26]
  ring

theorem real_model_fhbv2_sym (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, (cc_4 V u0 u1 f i ∧
          (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
          dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
          dist (f i) (f (i + 1)) < 2 * hminus) ∧
        ¬ (hl [u0, u1, f i] < 1.34) →
      0.0057 ≤ gg_mcell V f u0 u1 i := by

  intro i hcase
  obtain ⟨⟨h4, ⟨hd02, hd12⟩, hd03, hd13, hd23⟩, heta⟩ := hcase
  have hgg := GG_MCELL_QUARTER V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4
    ⟨hd02, hd12⟩ hd03 hd13 hd23 hr
  have hbank := proj_bank_FHBVYXZv2a hnl
  obtain ⟨hke, hhl4, hcvx, hncop, hwsub, hcc4, hcolA, hcolB, hleafA, hleafB, hnull,
    hbar4⟩ := CC_4_PROPS V u0 u1 w0 n f i hp hs hr hnc hn h4
  have hsetl : setOfList [u0, u1, f i] = ({u0, u1, f i} : Set V3) := by
    ext q; simp [setOfList]
  have hhlE : hl [u0, u1, f i]
      = eta_y (dist u0 u1) (dist u0 (f i)) (dist u1 (f i)) := by
    unfold hl
    rw [hsetl, RADV_ETAY u0 u1 (f i) hcolA]
  have hETAge : (1.34 : ℝ) ≤ eta_y (dist u0 u1) (dist u0 (f i))
      (dist u1 (f i)) := by
    rw [← hhlE]
    exact le_of_not_gt heta
  obtain ⟨hlo1, hhi1, hd02lo, -, hd03lo, -, hd23lo, -, hd12lo, -, hd13lo, -, hrad2lt, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  have hgamma : (0.0057 : ℝ) < gamma4fgcyP25 (dist u0 u1) (dist u0 (f i))
      (dist u0 (f (i + 1))) (dist (f i) (f (i + 1))) (dist u1 (f (i + 1)))
      (dist u1 (f i)) lmfun := by
    rcases hbank (dist u0 u1) (dist u0 (f (i + 1))) (dist u0 (f i))
        (dist (f i) (f (i + 1))) (dist u1 (f i)) (dist u1 (f (i + 1)))
        hlo1 hhi1 hd03lo (le_of_lt hd03) hd02lo (le_of_lt hd02)
        hd23lo (le_of_lt hd23) hd12lo (le_of_lt hd12) hd13lo (le_of_lt hd13)
      with hdisj | hdisj | hdisj
    · have h1 : gamma4fgcy (dist u0 u1) (dist u0 (f (i + 1))) (dist u0 (f i))
          (dist (f i) (f (i + 1))) (dist u1 (f i)) (dist u1 (f (i + 1))) lmfun
          = gamma4fgcyP25 (dist u0 u1) (dist u0 (f (i + 1))) (dist u0 (f i))
            (dist (f i) (f (i + 1))) (dist u1 (f i)) (dist u1 (f (i + 1))) lmfun := rfl
      rw [h1, p25w4_gamma4fgcy_sym23] at hdisj
      exact hdisj
    · have hr2 : yOfX rad2X (dist u0 u1) (dist u0 (f (i + 1))) (dist u0 (f i))
          (dist (f i) (f (i + 1))) (dist u1 (f i)) (dist u1 (f (i + 1)))
          = rad2YP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
            (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) := by
        rw [p25w4_rad2YP25_sym23 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))]
        rfl
      rw [hr2] at hdisj
      exact absurd hdisj (not_lt.mpr (le_of_lt hrad2lt))
    · exact absurd hdisj (not_lt.mpr
        ((sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1.34)
            (ETA_Y_POS_LE_ALT _ _ _)).mpr hETAge))
  rw [hgg]
  linarith

theorem CC_3_PROPS (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : pack_nonlinear_non_ox3q1h) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [u0, u1] w0 n f) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1))
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (hn : 1 < n)
    (hno4 : ¬ cc_4 V u0 u1 f i) :
    ccKe V [u0, u1, f i] = 3 ∧
      barV V 3 (ccUh V [u0, u1, f i]) ∧
      barV V 3 (ccUh V [u1, u0, f (i + 1)]) ∧
      betaBumpV1 V {u0, u1} (ccCell V [u0, u1, f i]) = 0 ∧
      betaBumpV1 V {u0, u1} (ccCell V [u1, u0, f (i + 1)]) = 0 ∧
      ccKe V [u1, u0, f (i + 1)] = 3 ∧
      ccCell V [u0, u1, f i] ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
      ccCell V [u1, u0, f (i + 1)] ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
      ccCell V [u0, u1, f i] ≠ ccCell V [u1, u0, f (i + 1)] ∧
      ¬ Collinear3 u0 u1 (f i) ∧ ¬ Collinear3 u0 u1 (f (i + 1)) ∧
      hl [u0, u1, f i] < Real.sqrt 2 ∧ hl [u0, u1, f (i + 1)] < Real.sqrt 2 ∧
      hl [u1, u0, f (i + 1)] < Real.sqrt 2 ∧
      leaf V [u0, u1, f i] ∧ leaf V [u0, u1, f (i + 1)] ∧
      leaf V [u1, u0, f (i + 1)] ∧
      2 ≤ dist u0 u1 ∧ 2 ≤ dist u0 (f i) ∧ 2 ≤ dist u0 (f (i + 1)) ∧
      2 ≤ dist u1 (f i) ∧ 2 ≤ dist u1 (f (i + 1)) ∧
      dist u0 u1 ≤ 2 * Real.sqrt 2 ∧ dist u0 (f i) ≤ 2 * Real.sqrt 2 ∧
      dist u0 (f (i + 1)) ≤ 2 * Real.sqrt 2 ∧
      dist u1 (f i) ≤ 2 * Real.sqrt 2 ∧
      dist u1 (f (i + 1)) ≤ 2 * Real.sqrt 2 ∧
      eta_y (dist u0 u1) (dist u0 (f i)) (dist u1 (f i)) < Real.sqrt 2 ∧
      eta_y (dist u0 u1) (dist u0 (f (i + 1))) (dist u1 (f (i + 1))) < Real.sqrt 2 ∧
      ¬ nullSet (ccCell V [u0, u1, f i]) ∧
      ¬ nullSet (ccCell V [u1, u0, f (i + 1)]) ∧
      azim_mcell V f u0 u1 i = azim u0 u1 (f i) (f (i + 1)) ∧
      (∃ y4, 2 ≤ y4 ∧ y4 ≤ 2 * Real.sqrt 2 ∧
        0 < deltaY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) y4
          (dist u1 (f (i + 1))) (dist u1 (f i)) ∧
        dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) y4
            (dist u1 (f (i + 1))) (dist u1 (f i)) ≤ azim u0 u1 (f i) (f (i + 1)) ∧
        2 ≤ rad2YP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) y4
          (dist u1 (f (i + 1))) (dist u1 (f i)) ∧
        (azim u0 u1 (f i) (f (i + 1)) < Real.pi ∧
            dist (f i) (f (i + 1)) ≤ 2 * Real.sqrt 2 →
          y4 = dist (f i) (f (i + 1)))) := by

  simp only [cc_4] at hno4
  have hd := NO_4CELL_IMP_K3 V (wedgeGe u0 u1 (f i) (f (i + 1))) [u0, u1] w0 n f i
    hp hs hr hnc rfl hn hno4
  obtain ⟨hk3b, hk3a, hsubA, hsubB, hne⟩ := hd
  simp [elV] at hk3b hk3a hsubA hsubB hne

  have hleafA : leaf V [u0, u1, f i] := LEAF_RANK_LEAF V u0 u1 w0 n f i hr
  have hleafB : leaf V [u0, u1, f (i + 1)] := LEAF_RANK_LEAF V u0 u1 w0 n f (i + 1) hr
  have hleafB2 : leaf V [u1, u0, f (i + 1)] := (ZASUVOR hp hs hleafB).1

  have hbarA : barV V 3 (ccUh V [u0, u1, f i]) :=
    (Classical.choose_spec (cc_uh_exists V [u0, u1, f i])) hp hs hleafA |>.1
  have hbarB : barV V 3 (ccUh V [u1, u0, f (i + 1)]) :=
    (Classical.choose_spec (cc_uh_exists V [u1, u0, f (i + 1)])) hp hs hleafB2 |>.1

  have hccA3 : ccCell V [u0, u1, f i] = mcell 3 V (ccUh V [u0, u1, f i]) := by
    show mcell (ccKe V [u0, u1, f i]) V (ccUh V [u0, u1, f i]) = _
    rw [hk3a]
  have hccB3 : ccCell V [u1, u0, f (i + 1)] = mcell 3 V (ccUh V [u1, u0, f (i + 1)]) := by
    show mcell (ccKe V [u1, u0, f (i + 1)]) V (ccUh V [u1, u0, f (i + 1)]) = _
    rw [hk3b]
  have hnnA : ¬ nullSet (ccCell V [u0, u1, f i]) :=
    CC_CELL_NOT_NULLSET (V := V) (ul := [u0, u1, f i]) hp hs hleafA
  have hnnB : ¬ nullSet (ccCell V [u1, u0, f (i + 1)]) :=
    CC_CELL_NOT_NULLSET (V := V) (ul := [u1, u0, f (i + 1)]) hp hs hleafB2
  have hbbA : betaBumpV1 V {u0, u1} (ccCell V [u0, u1, f i]) = 0 := by
    have heq : betaBumpV1 V {u0, u1} (ccCell V [u0, u1, f i]) =
        betaBump V {u0, u1} (mcell 3 V (ccUh V [u0, u1, f i])) := by rw [hccA3]; rfl
    rw [heq]
    refine BumpP4.MCELL_BUMP_0 V (ccUh V [u0, u1, f i]) {u0, u1} 3 (by omega) hp hs
      hbarA ?_
    rw [← hccA3]
    exact hnnA
  have hbbB : betaBumpV1 V {u0, u1} (ccCell V [u1, u0, f (i + 1)]) = 0 := by
    have heq : betaBumpV1 V {u0, u1} (ccCell V [u1, u0, f (i + 1)]) =
        betaBump V {u0, u1} (mcell 3 V (ccUh V [u1, u0, f (i + 1)])) := by
      rw [hccB3]; rfl
    rw [heq]
    refine BumpP4.MCELL_BUMP_0 V (ccUh V [u1, u0, f (i + 1)]) {u0, u1} 3 (by omega) hp hs
      hbarB ?_
    rw [← hccB3]
    exact hnnB

  obtain ⟨-, hd12i, hd02i, hd01i, hi12, hi02, hi01, hetai⟩ :=
    LEAF_DOMAIN V [u0, u1, f i] hs hp hleafA
  obtain ⟨-, hd12s, hd02s, -, hi12s, hi02s, -, hetas⟩ :=
    LEAF_DOMAIN V [u0, u1, f (i + 1)] hs hp hleafB
  have eV0 : ∀ (p q r : V3), elV [p, q, r] 0 = p := fun _ _ _ => rfl
  have eV1 : ∀ (p q r : V3), elV [p, q, r] 1 = q := fun _ _ _ => rfl
  have eV2 : ∀ (p q r : V3), elV [p, q, r] 2 = r := fun _ _ _ => rfl
  simp only [eV0, eV1, eV2] at hd12i hd02i hd01i hi12 hi02 hetai
  simp only [eV0, eV1, eV2] at hd12s hd02s hi12s hi02s hetas
  have hcolA : ¬ Collinear3 u0 u1 (f i) := by
    simpa using GBEWYFX (V := V) (ul := [u0, u1, f i]) hp hs hleafA
  have hcolB : ¬ Collinear3 u0 u1 (f (i + 1)) := by
    simpa using GBEWYFX (V := V) (ul := [u0, u1, f (i + 1)]) hp hs hleafB

  refine ⟨hk3a, hbarA, hbarB, hbbA, hbbB, hk3b, hsubA, hsubB, hne, hcolA, hcolB,
    hleafA.2, hleafB.2, hleafB2.2, hleafA, hleafB, hleafB2,
    hd01i, hd02i, hd02s, hd12i, hd12s, hi01.le, hi02.le, hi02s.le, hi12.le, hi12s.le,
    hetai, hetas,
    hnnA, hnnB,
    LEAF_RANK_REUHADY V [u0, u1] w0 n f i hn hp hs hsize hnc hr, ?_⟩
  obtain ⟨y4, hy4a, hy4b, hy4c, hy4d, hy4e, hy4f⟩ :=
    WEDGE3_Y4 V f w0 n i u0 u1 (dist u0 u1) (dist u0 (f i))
      (dist u0 (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) hnl hn hp hs hnc hr
      hcey hno4 rfl rfl rfl rfl rfl
  exact ⟨y4, hy4a, hy4b, hy4c, hy4d, hy4e, fun h => hy4f h.1 h.2⟩

theorem real_model_gckb (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, 0.606 ≤ azim_mcell V f u0 u1 i := by
  intro i
  have hbank := proj_bank_GCKBQEA hnl
  have hq8 : Real.sqrt 8 = 2 * Real.sqrt 2 := mi_sqrt8_eq
  by_cases h4 : cc_4 V u0 u1 f i
  · obtain ⟨hlo1, hhi1, hd02lo, hd02hi, hd03lo, hd03hi, hd23lo, hd23hi, hd12lo, hd12hi,
      hd13lo, hd13hi, -, -⟩ :=
      MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
    have haz := c_4_azim_mcell_dih_y V u0 u1 w0 n f i hn hp hs hsize h0 h1 hper hnc
      hcey hr h4
    rw [haz]
    have hb := hbank (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
      (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))
      hlo1 hhi1 hd02lo (le_trans (le_of_lt hd02hi) (le_of_eq hq8.symm))
      hd03lo (le_trans (le_of_lt hd03hi) (le_of_eq hq8.symm))
      hd23lo (le_trans (le_of_lt hd23hi) (le_of_eq hq8.symm))
      hd13lo (le_trans (le_of_lt hd13hi) (le_of_eq hq8.symm))
      hd12lo (le_trans (le_of_lt hd12hi) (le_of_eq hq8.symm))
    linarith
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      hd02lo, hd03lo, hd12lo, hd13lo, -, hd02hi, hd03hi, hd12hi, hd13hi,
      -, -, -, -, haz, y4, hy4lo, hy4hi, -, hdih, -, -⟩ :=
      CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn h4
    rw [haz]
    have hb := hbank (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) y4
      (dist u1 (f (i + 1))) (dist u1 (f i))
      hcey.1 hcey.2 hd02lo (le_trans hd02hi (le_of_eq hq8.symm)) hd03lo
      (le_trans hd03hi (le_of_eq hq8.symm)) hy4lo (le_trans hy4hi (le_of_eq hq8.symm))
      hd13lo (le_trans hd13hi (le_of_eq hq8.symm)) hd12lo (le_trans hd12hi (le_of_eq hq8.symm))
    linarith

private theorem p25w6_order_azim_sum2pi0 (x y z : V3) (n : ℕ) (g : ℕ → V3)
    (h1 : ¬ Collinear3 x y z) (h2 : ∀ i, i < n → ¬ Collinear3 x y (g i))
    (h3 : g n = g 0) (hn : 1 < n)
    (h4 : ∀ j k, j < n → k < n → j < k → azim x y z (g j) < azim x y z (g k)) :
    ∑ i ∈ Finset.Icc 0 (n - 1), azim x y (g i) (g (i + 1)) = 2 * Real.pi := by
  have hcol : ∀ i, i < n → ¬ Collinear3 x y (g i) := h2
  have key : ∀ p q, p < q → q < n →
      azim x y (g p) (g q) = azim x y z (g q) - azim x y z (g p) := by
    intro p q hpq hqn
    have hchain : azim x y z (g p) < azim x y z (g q) := h4 p q (by omega) hqn hpq
    have h := AZIM_BASE_SHIFT_LE x y z (g p) (g p) (g q)
      h1 (hcol p (by omega)) (hcol p (by omega)) (hcol q (by omega)) (le_refl _) hchain.le
    rw [azim_self] at h
    linarith
  have comp : ∀ p q, p < q → q < n →
      azim x y (g q) (g p)
        = 2 * Real.pi - (azim x y z (g q) - azim x y z (g p)) := by
    intro p q hpq hqn
    have hchain : azim x y z (g p) < azim x y z (g q) := h4 p q (by omega) hqn hpq
    have hpos : (0:ℝ) < azim x y (g p) (g q) := by
      rw [key p q hpq hqn]; linarith
    have hc := azim_compl (hcol p (by omega)) (hcol q (by omega))
    rw [key p q hpq hqn,
      if_neg (by rw [← key p q hpq hqn]; exact ne_of_gt hpos)] at hc
    exact hc
  have hIcc : Finset.Icc 0 (n - 1) = Finset.range n := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  rw [hIcc]

  have tel : ∀ m, 1 ≤ m → m ≤ n - 1 →
      ∑ i ∈ Finset.range m, azim x y (g i) (g (i + 1))
        = azim x y z (g m) - azim x y z (g 0) := by
    intro m hm1 hm2
    induction m with
    | zero => omega
    | succ k ih =>
      rw [Finset.sum_range_succ]
      rcases Nat.eq_zero_or_pos k with hk0 | hk1
      · subst hk0
        simp only [Finset.sum_range_zero, Finset.sum_empty, zero_add]
        have hstep := key 0 1 (by omega) (by omega)
        linarith
      · have hkm : k ≤ n - 1 := by omega
        have hstep := key k (k + 1) (by omega) (by omega)
        linarith [ih hk1 hkm]
  have hsplit : ∑ i ∈ Finset.range n, azim x y (g i) (g (i + 1))
      = (∑ i ∈ Finset.range (n - 1), azim x y (g i) (g (i + 1)))
        + azim x y (g (n - 1)) (g n) := by
    have hs := Finset.sum_range_succ (fun i => azim x y (g i) (g (i + 1))) (n - 1)
    rw [show n - 1 + 1 = n from by omega] at hs
    exact hs
  rw [hsplit]
  have hwrap : azim x y (g (n - 1)) (g n) = 2 * Real.pi
      - (azim x y z (g (n - 1)) - azim x y z (g 0)) := by
    rw [h3]
    exact comp 0 (n - 1) (by omega) (by omega)
  linarith [tel (n - 1) (by omega) (Nat.le_refl _)]

theorem real_model_sum_azim (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∑ i ∈ Finset.Icc 0 (n - 1), azim_mcell V f u0 u1 i = 2 * Real.pi := by
  have hfmem : ∀ j, f j ∈ s_leaf V [u0, u1] := by
    intro j
    have h1' : f j ∈ f '' (Set.univ : Set ℕ) := ⟨j, Set.mem_univ _, rfl⟩
    rw [hr.1] at h1'
    exact h1'
  have hcol : ∀ i, i < n → ¬ Collinear3 u0 u1 (f i) := by
    intro i _
    exact GBEWYFX (V := V) (ul := [u0, u1, f i]) hp hs (hfmem i).1
  have hper0 : f n = f 0 := by simpa using hr.2.1 0
  have hgrut := p25w6_order_azim_sum2pi0 u0 u1 w0 n f hnc hcol hper0 hn hr.2.2
  rw [← hgrut]
  exact Finset.sum_congr rfl fun i _ =>
    LEAF_RANK_REUHADY V [u0, u1] w0 n f i hn hp hs hsize hnc hr

theorem pkLeafRankCriticalEdge (V : Set V3) (hp : Packing V) (hs : saturated V)
    (hcc : ¬ cellClusterInequality V) (hnl : pack_nonlinear_non_ox3q1h) :
    ∃ u0 u1 n w0 f : _, 1 < n ∧ HasSizeP25 (s_leaf V [u0, u1]) n ∧ u0 ≠ u1 ∧
      hminus ≤ hl [u0, u1] ∧ hl [u0, u1] ≤ hplus ∧
      ¬ Collinear3 u0 u1 w0 ∧ leaf_rank V [u0, u1] w0 n f ∧
      u0 ∈ V ∧ u1 ∈ V ∧ periodic f n ∧
      (∀ j, leaf V [u0, u1, f j]) ∧ criticalEdgeY (dist u0 u1) ∧
      ∑ i ∈ Finset.Icc 0 (n - 1), gg_mcell V f u0 u1 i < 0 := by
  classical

  have hnot : ¬ ∀ u0 u1 : V3, u0 ≠ u1 → hminus ≤ hl [u0, u1] →
      hl [u0, u1] ≤ hplus →
      0 ≤ setSum {X | {u0, u1} ∈ edgeX V X ∧ X ∈ mcellSet V} fun X =>
        gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X :=
    fun h => hcc (CELL_CLUSTER_ESTIMATE_REDUCE V hp hs h)
  push Not at hnot
  obtain ⟨u0, u1, hu0ne, hlo, hhi, hneg⟩ := hnot
  set n : ℕ := (s_leaf V [u0, u1]).ncard with hn_def
  have hfin : (s_leaf V [u0, u1]).Finite := S_LEAF_FINITE V [u0, u1] hp hs
  have hsize : HasSizeP25 (s_leaf V [u0, u1]) n := ⟨hfin, hn_def.symm⟩

  have hn1 : 1 < n := by
    by_contra hle
    push Not at hle
    have hle' : Set.ncard (s_leaf V [u0, u1]) ≤ 1 := hn_def ▸ hle
    have hnn := CELL_CLUSTER_N_LE_1 V u0 u1 hnl hp hs hlo hhi hle'
    exact absurd hnn (not_le.mpr hneg)
  have hn0 : 0 < n := by omega

  have hw0 : ∃ w0 : V3, ¬ Collinear3 u0 u1 w0 := by
    have hdiff : u1 - u0 ≠ 0 := sub_ne_zero.mpr hu0ne.symm
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, (((u1 - u0 : V3)) : Fin 3 → ℝ) i ≠ 0 := by
      by_contra h
      push Not at h
      exact hdiff (by ext j; exact h j)
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ i := by
      fin_cases i
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    refine ⟨u0 + (WithLp.toLp 2 ((Pi.single j (1 : ℝ) : Fin 3 → ℝ)) : V3), ?_⟩
    intro hc
    obtain ⟨c, hc⟩ :=
      (collinear3_iff_smul (v := u0) (w := u1)
        (w1 := (u0 + (WithLp.toLp 2 ((Pi.single j (1 : ℝ) : Fin 3 → ℝ)) : V3)))
        hu0ne.symm).mp hc
    have hc' : (WithLp.toLp 2 ((Pi.single j (1 : ℝ) : Fin 3 → ℝ)) : V3) =
        c • (u1 - u0) := by
      rw [add_sub_cancel_left] at hc
      exact hc
    have hleft : (((WithLp.toLp 2 ((Pi.single j (1 : ℝ) : Fin 3 → ℝ)) : V3)) :
        Fin 3 → ℝ) i = 0 := by
      show (Pi.single j (1 : ℝ) : Fin 3 → ℝ) i = 0
      exact Pi.single_eq_of_ne (Ne.symm hj) 1
    have hcoord : (((c • (u1 - u0) : V3)) : Fin 3 → ℝ) i =
        c * (((u1 - u0 : V3)) : Fin 3 → ℝ) i := rfl
    have hzero : c * (((u1 - u0 : V3)) : Fin 3 → ℝ) i = 0 := by
      have hcf := congrFun (congrArg (fun x : V3 => ((x : V3) : Fin 3 → ℝ)) hc') i
      rw [hleft, hcoord] at hcf
      exact hcf.symm
    have hc0 : c = 0 := by
      rcases mul_eq_zero.mp hzero with h | h
      · exact h
      · exact absurd h hi
    have hz : (((WithLp.toLp 2 ((Pi.single j (1 : ℝ) : Fin 3 → ℝ)) : V3)) :
        Fin 3 → ℝ) j = 0 := by
      have hcf := congrArg (fun x : V3 => ((x : V3) : Fin 3 → ℝ)) hc'
      rw [hcf, hc0, zero_smul]
      rfl
    have h1 : (((WithLp.toLp 2 ((Pi.single j (1 : ℝ) : Fin 3 → ℝ)) : V3)) :
        Fin 3 → ℝ) j = 1 := by
      show (Pi.single j (1 : ℝ) : Fin 3 → ℝ) j = 1
      exact Pi.single_eq_same j 1
    rw [h1] at hz
    exact one_ne_zero hz
  obtain ⟨w0, hnc⟩ := hw0

  obtain ⟨f, hfimg, hfper, hfmono⟩ := LEAF_RANKING_LEMMA V [u0, u1] w0 n hn0 hp hs hsize hnc
  have hr : leaf_rank V [u0, u1] w0 n f := ⟨hfimg, hfper, hfmono⟩
  have hleaf : ∀ j, leaf V [u0, u1, f j] := by
    intro j
    have hm := LEAF_RANK_S_LEAF V [u0, u1] w0 n f j hr
    exact hm.1
  have hmemV : u0 ∈ V ∧ u1 ∈ V := by
    have hbar : barV V 2 [u0, u1, f 0] := (hleaf 0).1
    have hsub := BARV_SUBSET V 2 [u0, u1, f 0] hbar
    constructor
    · exact hsub (by simp [setOfList])
    · exact hsub (by simp [setOfList])
  have hper : periodic f n := LEAF_RANK_PERIODIC V [u0, u1] w0 n f hr
  have hcey : criticalEdgeY (dist u0 u1) := by
    unfold criticalEdgeY
    have h2 := HL_2 u0 u1
    constructor <;> linarith

  have hgg := LEAF_RANK_GG_SUM V [u0, u1] w0 n f hn1 hp hs hsize hmemV.1 hmemV.2 hnc hr
  have hgg' : ∑ i ∈ Finset.Icc 0 (n - 1), gg_mcell V f u0 u1 i =
      setSum {X : Set V3 | X ∈ mcellSet V ∧ ({u0, u1} : Set V3) ∈ edgeX V X}
        (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X) := hgg
  have hseteq : {X : Set V3 | X ∈ mcellSet V ∧ ({u0, u1} : Set V3) ∈ edgeX V X}
      = {X : Set V3 | ({u0, u1} : Set V3) ∈ edgeX V X ∧ X ∈ mcellSet V} := by
    ext X
    exact and_comm
  have hneg2 : ∑ i ∈ Finset.Icc 0 (n - 1), gg_mcell V f u0 u1 i < 0 := by
    rw [hgg', p25w3_setSum_congr hseteq]
    exact hneg
  exact ⟨u0, u1, n, w0, f, hn1, hsize, hu0ne, hlo, hhi, hnc, hr, hmemV.1, hmemV.2,
    hper, hleaf, hcey, hneg2⟩

theorem pkLeafRankAzimPointwise (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, azim_mcell V f u0 u1 i = azim u0 u1 (f i) (f (i + 1)) := by

  intro i
  exact LEAF_RANK_REUHADY V [u0, u1] w0 n f i hn hp hs hsize hnc hr

theorem LEAF_RANK_PROPS (V : Set V3) (hp : Packing V) (hs : saturated V)
    (hcc : ¬ cellClusterInequality V) (hnl : pack_nonlinear_non_ox3q1h) :
    ∃ u0 u1 n w0 f : _, 1 < n ∧ HasSizeP25 (s_leaf V [u0, u1]) n ∧ u0 ≠ u1 ∧
      hminus ≤ hl [u0, u1] ∧ hl [u0, u1] ≤ hplus ∧
      ¬ Collinear3 u0 u1 w0 ∧ leaf_rank V [u0, u1] w0 n f ∧
      u0 ∈ V ∧ u1 ∈ V ∧ periodic f n ∧
      (∀ j, leaf V [u0, u1, f j]) ∧ criticalEdgeY (dist u0 u1) ∧
      ∑ i ∈ Finset.Icc 0 (n - 1), gg_mcell V f u0 u1 i < 0 ∧
      ∑ i ∈ Finset.Icc 0 (n - 1), azim_mcell V f u0 u1 i = 2 * Real.pi ∧
      (∀ i, azim_mcell V f u0 u1 i = azim u0 u1 (f i) (f (i + 1))) ∧
      cc_bool_model_v11 (cc_data_v8 V f u0 u1) ∧
      cc_bool_prep_v11 (cc_data_v8 V f u0 u1) := by
  obtain ⟨u0, u1, n, w0, f, hn, hsize, hu0ne, hlo, hhi, hnc, hr, h0, h1, hper,
    hleaf, hcey, hneg⟩ := pkLeafRankCriticalEdge V hp hs hcc hnl
  refine ⟨u0, u1, n, w0, f, hn, hsize, hu0ne, hlo, hhi, hnc, hr, h0, h1, hper,
    hleaf, hcey, hneg, ?_, ?_, ?_, ?_⟩
  ·
    exact real_model_sum_azim V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc
      hcey hr
  ·
    exact pkLeafRankAzimPointwise V u0 u1 w0 n f hn hp hs hsize h0 h1 hper hnc
      hcey hr
  ·
    exact cc_bool_model_data V f w0 n u0 u1 hnl hn hp hs hsize h0 h1 hnc hcey hr
  ·
    exact cc_prep_model_data V f w0 n u0 u1 hn hp hs hnc hr

theorem ox3q1h_merge_combine {τ c1 c2 c3 c4 b1 b2 b3 b4 d1 d2 d3 d4 y12 y23 y34 y41 : ℝ}
    {Y bbA bbB γβ γ2 γ3 γ4 dih1 dih2 dih3 dih4 a12 a14 a23 a34 b12 b14 b23 b34 : ℝ}
    (hsum : dih1 + dih2 + dih3 + dih4 = 2 * Real.pi)
    (hbeta : γβ / 2 + (bbA - bbB) + τ * dih1 + b1 * Y + c1 * (a12 + a14 + b14 + b12) + d1 > 0)
    (hq2 : γ2 + τ * dih2 + b2 * Y + c2 * (a23 + a12 + b12 + b23) + d2 > 0)
    (hq3 : γ3 + τ * dih3 + b3 * Y + c3 * (a34 + a23 + b23 + b34) + d3 > 0)
    (hq4 : γ4 + τ * dih4 + b4 * Y + c4 * (a14 + a34 + b34 + b14) + d4 > 0)
    (hconst : 2 * Real.pi * τ + (b1 + b2 + b3 + b4) * Y + 2 * (c1 + c2) * y12
        + 2 * (c2 + c3) * y23 + 2 * (c3 + c4) * y34 + 2 * (c4 + c1) * y41
        + (d1 + d2 + d3 + d4) < 0)
    (hy12 : y12 = (a12 + b12) / 2) (hy23 : y23 = (a23 + b23) / 2)
    (hy34 : y34 = (a34 + b34) / 2) (hy41 : y41 = (a14 + b14) / 2) :
    0 < γβ / 2 + (bbA - bbB) + γ2 + γ3 + γ4 := by
  have hsum' : τ * dih1 + τ * dih2 + τ * dih3 + τ * dih4 = 2 * Real.pi * τ := by
    rw [← mul_add, ← mul_add, ← mul_add, hsum]
    ring
  rw [hy12, hy23, hy34, hy41] at hconst
  have hcross : c1 * (a12 + a14 + b14 + b12) + c2 * (a23 + a12 + b12 + b23)
      + c3 * (a34 + a23 + b23 + b34) + c4 * (a14 + a34 + b34 + b14)
      = 2 * (c1 + c2) * ((a12 + b12) / 2) + 2 * (c2 + c3) * ((a23 + b23) / 2)
        + 2 * (c3 + c4) * ((a34 + b34) / 2) + 2 * (c4 + c1) * ((a14 + b14) / 2) := by
    ring
  linarith

end Kepler.Text
