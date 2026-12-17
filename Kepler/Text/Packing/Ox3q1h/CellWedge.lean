/-
Kepler.Text.Packing.Ox3q1h.CellWedge — Modular `OXLZLEZ` / 3q1h cell-cluster layer.
-/
module

public import Kepler.Text.Packing.Ox3q1h.LeafOrder

@[expose] public section

/-!
# Cell-Wedge Classification and Boolean Model Data (`Kepler.Text.Packing.Ox3q1h.CellWedge`)

Classifies 3-cells and 4-cells occupying consecutive leaf wedges (`K4_CC_WIM`,
`K3_CC_WIM_ALT`, `NO_4CELL_IMP_K3`), links the spine cluster to `JSPEVYT_EXPLICIT`,
and proves the boolean model and preparation invariants (`cc_bool_model_data`,
`cc_prep_model_data`) for the periodic cell-cluster model `cc_data_v8`.
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Pointwise

theorem LEAF_RANK4_CHI_MSB (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ)
    (f : ℕ → V3) (i : ℕ) (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n) (hi : i < n)
    (hnn : ¬ nullSet (mcell4 V ul))
    (hw : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    0 < chiMsb [elV ul 0, elV ul 1, f i] (f (i + 1)) := by

  have hlt := MCELL4_AZIM_LT_PI V ul w0 n f i hp hs hr hb hnc hn hnn hw
  have hnz : azim (elV ul 0) (elV ul 1) (f i) (f (i + 1)) ≠ 0 := by
    have hiff := LEAF_RANK_AZIM_INJ V ul w0 n f i (i + 1) hs hp (by omega) hnc hr
    intro hcontra
    have heq := hiff.mp hcontra
    rw [Nat.mod_eq_of_lt hi] at heq
    by_cases hlt1 : i + 1 < n
    · rw [Nat.mod_eq_of_lt hlt1] at heq
      omega
    · have hlen : i + 1 = n := by omega
      rw [← hlen, Nat.mod_self] at heq
      omega
  have hcol1 : ¬ Collinear3 0 (elV ul 1 - elV ul 0) (f i - elV ul 0) :=
    fun hc => (LEAF_RANK_COLLINEAR V [elV ul 0, elV ul 1] w0 n f i hp hs hr)
      ((p25h4_collinear3_zero_sub).mpr hc)
  have hcol2 : ¬ Collinear3 0 (elV ul 1 - elV ul 0) (f (i + 1) - elV ul 0) :=
    fun hc => (LEAF_RANK_COLLINEAR V [elV ul 0, elV ul 1] w0 n f (i + 1) hp hs hr)
      ((p25h4_collinear3_zero_sub).mpr hc)
  have hsub := azim_sub_self (elV ul 0) (elV ul 1) (f i) (f (i + 1))
  obtain ⟨t, htpos, hsin⟩ := JBDNJJB hcol1 hcol2
  have hspos : 0 < Real.sin (azim 0 (elV ul 1 - elV ul 0) (f i - elV ul 0)
      (f (i + 1) - elV ul 0)) := by
    rw [← hsub]
    exact Real.sin_pos_of_pos_of_lt_pi
      (lt_of_le_of_ne (azim_nonneg _ _ _ _) (Ne.symm hnz)) hlt
  have hC : 0 < (crossProduct ((elV ul 1 - elV ul 0 : V3) : Fin 3 → ℝ)
      ((f i - elV ul 0 : V3) : Fin 3 → ℝ)) ⬝ᵥ
    ((f (i + 1) - elV ul 0 : V3) : Fin 3 → ℝ) := by
    by_contra hle
    push_neg at hle
    have htc := mul_le_mul_of_nonneg_left hle htpos.le
    rw [mul_zero, ← hsin] at htc
    exact absurd htc (not_le.mpr hspos)
  show 0 < (crossProduct ((elV ul 1 - elV ul 0 : V3) : Fin 3 → ℝ)
      ((f i - elV ul 0 : V3) : Fin 3 → ℝ)) ⬝ᵥ
    ((f (i + 1) - elV ul 0 : V3) : Fin 3 → ℝ)
  exact hC

theorem LEAF_RANK4_CHI_MSB_ALT (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ)
    (f : ℕ → V3) (i : ℕ) (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hnn : ¬ nullSet (mcell4 V ul))
    (hw : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    0 < chiMsb [elV ul 0, elV ul 1, f i] (f (i + 1)) := by

  obtain ⟨j, hjlt, hfj, hfsj⟩ := PERIODIC_REDUCE_MOD (by omega)
    (LEAF_RANK_PERIODIC V ul w0 n f hr) i
  rw [hfj, hfsj]
  exact LEAF_RANK4_CHI_MSB V ul w0 n f j hp hs hb hr hnc hn hjlt hnn
    (by rw [← hfj, ← hfsj]; exact hw)

theorem CC_CELL_WEDGE_MATCH_UH (V : Set V3) (ul : List V3) (u0 u1 w0 : V3) (n : ℕ)
    (f : ℕ → V3) (i j : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (he : ({u0, u1} : Set V3) = {elV ul 0, elV ul 1})
    (hw : ccCell V [u0, u1, f j] ⊆
      wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)))
    (hk : ccKe V [u0, u1, f j] = 4) :
    ({f j, (ccUh V [u0, u1, f j]).getD 3 0} : Set V3) = {f i, f (i + 1)} := by

  classical
  have h01 : elV ul 0 ≠ elV ul 1 := fun hcon => hnc (collinear3_of_eq hcon.symm)
  have hleafk : ∀ k : ℕ, leaf V [elV ul 0, elV ul 1, f k] := fun k =>
    s_leaf_leaf V [elV ul 0, elV ul 1] (f k)
      (LEAF_RANK_S_LEAF V [elV ul 0, elV ul 1] w0 n f k hr)

  have hswap : (u0 = elV ul 0 ∧ u1 = elV ul 1) ∨ (u0 = elV ul 1 ∧ u1 = elV ul 0) := by
    have h0 : u0 = elV ul 0 ∨ u0 = elV ul 1 := by
      have hm : u0 ∈ ({u0, u1} : Set V3) := by simp
      rw [he] at hm
      simpa using hm
    have h1' : u1 = elV ul 0 ∨ u1 = elV ul 1 := by
      have hm : u1 ∈ ({u0, u1} : Set V3) := by simp
      rw [he] at hm
      simpa using hm
    rcases h0 with h0 | h0
    · rcases h1' with h1' | h1'
      · exfalso
        rw [h0, h1'] at he
        have hm : elV ul 1 ∈ ({elV ul 0, elV ul 0} : Set V3) := by rw [he]; simp
        rcases hm with hcon | hcon
        · exact h01 hcon.symm
        · exact h01 (Set.mem_singleton_iff.1 hcon).symm
      · exact Or.inl ⟨h0, h1'⟩
    · rcases h1' with h1' | h1'
      · exact Or.inr ⟨h0, h1'⟩
      · exfalso
        rw [h0, h1'] at he
        have hm : elV ul 0 ∈ ({elV ul 1, elV ul 1} : Set V3) := by rw [he]; simp
        rcases hm with hcon | hcon
        · exact h01 hcon
        · exact h01 (Set.mem_singleton_iff.1 hcon)
  have hlL : leaf V [u0, u1, f j] := by
    rcases hswap with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · rw [e0, e1]; exact hleafk j
    · exact (ZASUVOR hp hs (by rw [e0, e1]; exact hleafk j)).1

  have hcc : ccCell V [u0, u1, f j] = mcell4 V (ccUh V [u0, u1, f j]) := by
    show mcell (ccKe V [u0, u1, f j]) V (ccUh V [u0, u1, f j]) = _
    rw [hk]
    simp [mcell]
  have hnncc : ¬ nullSet (mcell4 V (ccUh V [u0, u1, f j])) := by
    rw [← hcc]; exact CC_CELL_NOT_NULLSET hp hs hlL

  have hst : ({elV ul 0, elV ul 1} : Set V3)
      ∈ edgeX V (mcell4 V (ccUh V [u0, u1, f j])) := by
    have h9 := STEM_EDGEX (V := V) (ul := [u0, u1, f j]) hp hs hlL
    rw [(EL_CC_UH (V := V) (ul := [u0, u1, f j]) hp hs hlL).1,
      (EL_CC_UH (V := V) (ul := [u0, u1, f j]) hp hs hlL).2.1, hcc] at h9
    rw [← he]
    simpa using h9
  obtain ⟨vl, hbarvl, hv0, hv1, hcarr⟩ := MCELL4_EDGE_FIRST (V := V)
    (ul := ccUh V [u0, u1, f j]) (u := elV ul 0) (v := elV ul 1) hs hp
    ((Classical.choose_spec (cc_uh_exists V [u0, u1, f j])) hp hs hlL).1 hst

  have hnn : ¬ nullSet (mcell4 V vl) := by rw [← hcarr]; exact hnncc
  have h0 : elV vl 0 = elV ul 0 := hv0.symm
  have h1' : elV vl 1 = elV ul 1 := hv1.symm
  have hr' : leaf_rank V [elV vl 0, elV vl 1] w0 n f := by
    rw [h0, h1']
    exact hr
  have hnc0 : ¬ Collinear3 (elV vl 0) (elV vl 1) w0 := by
    rw [h0, h1']
    exact hnc

  have hwvl : mcell4 V vl ⊆ wedgeGe (elV vl 0) (elV vl 1) (f i) (f (i + 1)) := by
    rw [h0, h1', ← hcarr, ← hcc]
    exact hw
  have hfi := MCELL4_FI V vl w0 n f i hp hs hr' hbarvl hnc0 hn hnn hwvl
  have hfiel := MCELL4_FI_EL V vl w0 n f i hp hs hr' hbarvl hnc0 hn hnn hwvl
  have hcard := MCELL4_CARD4 V vl hp hs hbarvl hnn

  have hsett : setOfList (ccUh V [u0, u1, f j])
      = ({u0, u1, f j, (ccUh V [u0, u1, f j]).getD 3 0} : Set V3) := by
    rw [SET_OF_LIST_CC_UH hs hp hlL, (EL_CC_UH (V := V) (ul := [u0, u1, f j]) hp hs hlL).1,
      (EL_CC_UH (V := V) (ul := [u0, u1, f j]) hp hs hlL).2.1,
      (EL_CC_UH (V := V) (ul := [u0, u1, f j]) hp hs hlL).2.2]
    ext q
    rcases hswap with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, e0, e1]
      simp
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, e0, e1]
      simp

  have hinds : ¬ affineDependent ({elV vl 0, elV vl 1, f i, f (i + 1)} : Set V3) := by
    intro haff
    refine hnn ?_
    rw [hfi]
    exact p25h4_coplanar_hull_null (p25g_affdep4_coplanar haff)
  have hindt : ¬ affineDependent (setOfList (ccUh V [u0, u1, f j])) := by
    intro haff
    have haff2 : affineDependent
        ({u0, u1, f j, (ccUh V [u0, u1, f j]).getD 3 0} : Set V3) := by
      rwa [hsett] at haff
    refine hnncc ?_
    rw [← hcc, CC_CELL4 hp hs hlL hk, hsett]
    exact p25h4_coplanar_hull_null (p25g_affdep4_coplanar haff2)

  have hconv : convexHull ℝ ({elV vl 0, elV vl 1, f i, f (i + 1)} : Set V3)
      = convexHull ℝ (setOfList (ccUh V [u0, u1, f j])) := by
    rw [← hfi, ← hcarr, ← hcc, CC_CELL4 hp hs hlL hk]
  have hseteq : ({elV vl 0, elV vl 1, f i, f (i + 1)} : Set V3)
      = setOfList (ccUh V [u0, u1, f j]) :=
    (CONVEX_HULL_EQ_EQ_SET_EQ _ _ hinds hindt).mp hconv

  have hv0' : elV vl 0 = elV ul 0 := hv0.symm
  have hv1' : elV vl 1 = elV ul 1 := hv1.symm
  have hA : ({elV vl 0, elV vl 1, f i, f (i + 1)} : Set V3)
      = ({elV vl 0, elV vl 1, elV vl 2, elV vl 3} : Set V3) := by
    rw [show ({elV vl 0, elV vl 1, f i, f (i + 1)} : Set V3)
        = insert (elV vl 0) (insert (elV vl 1) ({f i, f (i + 1)} : Set V3)) from rfl,
      show ({elV vl 0, elV vl 1, elV vl 2, elV vl 3} : Set V3)
        = insert (elV vl 0) (insert (elV vl 1) ({elV vl 2, elV vl 3} : Set V3)) from rfl,
      hfiel]
  have hB : ({u0, u1, f i, f (i + 1)} : Set V3)
      = ({elV vl 0, elV vl 1, f i, f (i + 1)} : Set V3) := by
    ext q
    rcases hswap with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, e0, e1, hv0', hv1']
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, e0, e1, hv0', hv1']
      tauto
  have hcard4 : Set.ncard ({u0, u1, f i, f (i + 1)} : Set V3) = 4 := by
    rw [hB, hA]
    exact hcard

  have hseteq2 : ({u0, u1, f i, f (i + 1)} : Set V3)
      = {u0, u1, f j, (ccUh V [u0, u1, f j]).getD 3 0} := by
    rw [hB, hseteq, hsett]
  have hfinal := CARD4_IN_PAIRS (a := u0) (b := u1) (c := f i)
    (d := f (i + 1)) (e := f j) (f := (ccUh V [u0, u1, f j]).getD 3 0) hcard4 hseteq2
  exact hfinal.symm

theorem K4_CC_WI_ALT (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hk : ccKe V [elV ul 0, elV ul 1, f i] = 4) :
    ccCell V [elV ul 0, elV ul 1, f i] ⊆
      wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)) := by

  classical
  have hn0 : n ≠ 0 := by omega
  have hper : periodic f n := LEAF_RANK_PERIODIC V [elV ul 0, elV ul 1] w0 n f hr
  have hfpre : f (i + (n - 1) + 1) = f i := by
    rw [show i + (n - 1) + 1 = i + n - 1 + 1 from by omega]
    exact F_SUC_PRE hn0 hper i
  rcases CC_CELL_SUBSET_WEDGE V ul (elV ul 0) (elV ul 1) w0 n f i hp hs hr hn rfl hnc with
    hgoal | hB
  · exact hgoal
  · exfalso
    have hleafk : ∀ k : ℕ, leaf V [elV ul 0, elV ul 1, f k] := fun k =>
      s_leaf_leaf V [elV ul 0, elV ul 1] (f k)
        (LEAF_RANK_S_LEAF V [elV ul 0, elV ul 1] w0 n f k hr)
    have hlL : leaf V [elV ul 0, elV ul 1, f i] := hleafk i
    have hbuh : barV V 3 (ccUh V [elV ul 0, elV ul 1, f i]) :=
      (Classical.choose_spec (cc_uh_exists V [elV ul 0, elV ul 1, f i])) hp hs hlL |>.1
    obtain ⟨e0, e1, -⟩ := EL_CC_UH (V := V) (ul := [elV ul 0, elV ul 1, f i]) hp hs hlL
    have h0' : elV (ccUh V [elV ul 0, elV ul 1, f i]) 0 = elV ul 0 := e0
    have h1' : elV (ccUh V [elV ul 0, elV ul 1, f i]) 1 = elV ul 1 := e1
    have hcc : ccCell V [elV ul 0, elV ul 1, f i] =
        mcell4 V (ccUh V [elV ul 0, elV ul 1, f i]) := by
      show mcell (ccKe V [elV ul 0, elV ul 1, f i]) V (ccUh V [elV ul 0, elV ul 1, f i]) = _
      rw [hk]
      simp [mcell]
    have hnnuh : ¬ nullSet (mcell4 V (ccUh V [elV ul 0, elV ul 1, f i])) := by
      rw [← hcc]
      exact CC_CELL_NOT_NULLSET hp hs hlL

    have hruh : leaf_rank V [elV (ccUh V [elV ul 0, elV ul 1, f i]) 0,
        elV (ccUh V [elV ul 0, elV ul 1, f i]) 1] w0 n f := by
      rw [h0', h1']
      exact hr
    have hncuh : ¬ Collinear3 (elV (ccUh V [elV ul 0, elV ul 1, f i]) 0)
        (elV (ccUh V [elV ul 0, elV ul 1, f i]) 1) w0 := by
      rw [h0', h1']
      exact hnc
    have hw1 : mcell4 V (ccUh V [elV ul 0, elV ul 1, f i]) ⊆
        wedgeGe (elV ul 0) (elV ul 1) (f (i + (n - 1))) (f i) := by
      rw [← hcc]
      exact hB
    have hw2 : mcell4 V (ccUh V [elV ul 0, elV ul 1, f i]) ⊆
        wedgeGe (elV (ccUh V [elV ul 0, elV ul 1, f i]) 0)
          (elV (ccUh V [elV ul 0, elV ul 1, f i]) 1)
          (f (i + (n - 1))) (f (i + (n - 1) + 1)) := by
      rw [h0', h1', hfpre]
      exact hw1
    have hchi1 : 0 < chiMsb [elV ul 0, elV ul 1, f (i + (n - 1))] (f i) := by
      have h := LEAF_RANK4_CHI_MSB_ALT (V := V) (ul := ccUh V [elV ul 0, elV ul 1, f i])
        (w0 := w0) (n := n) (f := f) (i := i + (n - 1)) hp hs hbuh hruh hncuh hn hnnuh hw2
      rw [h0', h1', hfpre] at h
      exact h

    have hchi2 : 0 < chiMsb [elV ul 0, elV ul 1, f i]
        ((ccUh V [elV ul 0, elV ul 1, f i]).getD 3 0) :=
      K4_CHI_MSB_POS (V := V) (ul := [elV ul 0, elV ul 1, f i]) hp hs hlL hk

    have hwM : ccCell V [elV ul 0, elV ul 1, f i] ⊆
        wedgeGe (elV ul 0) (elV ul 1) (f (i + (n - 1))) (f (i + (n - 1) + 1)) := by
      rw [hfpre]
      exact hB
    have hm := CC_CELL_WEDGE_MATCH_UH (V := V) (ul := ul) (u0 := elV ul 0) (u1 := elV ul 1)
      (w0 := w0) (n := n) (f := f) (i := i + (n - 1)) (j := i) hp hs hr hnc hn rfl hwM hk
    rw [hfpre] at hm
    have hmem : f (i + (n - 1)) ∈
        ({f i, (ccUh V [elV ul 0, elV ul 1, f i]).getD 3 0} : Set V3) := by
      have hx : f (i + (n - 1)) ∈ ({f (i + (n - 1)), f i} : Set V3) :=
        Set.mem_insert _ _
      rw [← hm] at hx
      exact hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with hA' | hB'
    ·
      have haz : azim (elV ul 0) (elV ul 1) (f i) (f (i + (n - 1))) = 0 := by
        rw [hA']
        exact azim_self _ _ _
      have himod := (LEAF_RANK_AZIM_INJ V [elV ul 0, elV ul 1] w0 n f i (i + (n - 1)) hs hp
        hn0 hnc hr).1 haz
      exact MOD_INJ1_ALT_p25 hn0 (by omega) (by omega) i himod
    ·
      have hchi2' : 0 < chiMsb [elV ul 0, elV ul 1, f i] (f (i + (n - 1))) := by
        rw [hB']
        exact hchi2
      have hswap := chi_msb_swap_23 (elV ul 0) (elV ul 1) (f i) (f (i + (n - 1)))
      rw [hswap] at hchi2'
      linarith

theorem K4_CC_WIM (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hk : ccKe V [elV ul 1, elV ul 0, f i] = 4) :
    ccCell V [elV ul 1, elV ul 0, f i] ⊆
      wedgeGe (elV ul 0) (elV ul 1) (f (i + (n - 1))) (f i) := by

  classical
  have hn0 : n ≠ 0 := by omega
  have hper : periodic f n := LEAF_RANK_PERIODIC V [elV ul 0, elV ul 1] w0 n f hr
  have hfpre : f (i + (n - 1) + 1) = f i := by
    rw [show i + (n - 1) + 1 = i + n - 1 + 1 from by omega]
    exact F_SUC_PRE hn0 hper i
  have hpair : ({elV ul 1, elV ul 0} : Set V3) = {elV ul 0, elV ul 1} := by
    rw [Set.pair_comm]
  rcases CC_CELL_SUBSET_WEDGE V ul (elV ul 1) (elV ul 0) w0 n f i hp hs hr hn hpair hnc with
    hA | hgoal
  · exfalso
    have hleafk : ∀ k : ℕ, leaf V [elV ul 0, elV ul 1, f k] := fun k =>
      s_leaf_leaf V [elV ul 0, elV ul 1] (f k)
        (LEAF_RANK_S_LEAF V [elV ul 0, elV ul 1] w0 n f k hr)
    have hlLb : leaf V [elV ul 1, elV ul 0, f i] := (ZASUVOR hp hs (hleafk i)).1
    obtain ⟨g0, g1, g2⟩ := EL_CC_UH (V := V) (ul := [elV ul 1, elV ul 0, f i]) hp hs hlLb
    have g0' : elV (ccUh V [elV ul 1, elV ul 0, f i]) 0 = elV ul 1 := g0
    have g1' : elV (ccUh V [elV ul 1, elV ul 0, f i]) 1 = elV ul 0 := g1
    have g2' : elV (ccUh V [elV ul 1, elV ul 0, f i]) 2 = f i := g2
    have hbuh : barV V 3 (ccUh V [elV ul 1, elV ul 0, f i]) :=
      (Classical.choose_spec (cc_uh_exists V [elV ul 1, elV ul 0, f i])) hp hs hlLb |>.1
    have hcc : ccCell V [elV ul 1, elV ul 0, f i] =
        mcell4 V (ccUh V [elV ul 1, elV ul 0, f i]) := by
      show mcell (ccKe V [elV ul 1, elV ul 0, f i]) V (ccUh V [elV ul 1, elV ul 0, f i]) = _
      rw [hk]
      simp [mcell]
    have hnnuh : ¬ nullSet (mcell4 V (ccUh V [elV ul 1, elV ul 0, f i])) := by
      rw [← hcc]
      exact CC_CELL_NOT_NULLSET hp hs hlLb

    have hk3 : ¬ (ccKe V [elV ul 1, elV ul 0, f i] = 3) := by
      intro hc
      rw [hc] at hk
      norm_num at hk
    have hcard := CC_CELL_EXTREME_CARD (V := V) (ul := [elV ul 1, elV ul 0, f i])
      (pp := (ccUh V [elV ul 1, elV ul 0, f i]).getD 3 0) hp hs hlLb (by rw [if_neg hk3])
    have hsetuh : setOfList (ccUh V [elV ul 1, elV ul 0, f i]) =
        {elV (ccUh V [elV ul 1, elV ul 0, f i]) 0, elV (ccUh V [elV ul 1, elV ul 0, f i]) 1,
          elV (ccUh V [elV ul 1, elV ul 0, f i]) 2, elV (ccUh V [elV ul 1, elV ul 0, f i]) 3} :=
      BARV3_SET_OF_LIST4 V _ hp hbuh
    have hcard' : Set.ncard (setOfList (ccUh V [elV ul 1, elV ul 0, f i])) = 4 := by
      rw [hsetuh]
      exact hcard
    have hsE : setOfList (ccUh V [elV ul 1, elV ul 0, f i]) =
        setOfList [elV ul 0, elV ul 1, f i,
          (ccUh V [elV ul 1, elV ul 0, f i]).getD 3 0] := by
      rw [hsetuh, g0', g1', g2']
      ext q
      simp only [setOfList, List.mem_cons, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_setOf_eq, List.not_mem_nil]
      tauto
    have hrep := MCELL4_REPARAM (V := V) (ul := ccUh V [elV ul 1, elV ul 0, f i])
      (vl := [elV ul 0, elV ul 1, f i, (ccUh V [elV ul 1, elV ul 0, f i]).getD 3 0]) hp hs
      hcard' hsE rfl hnnuh hbuh
    obtain ⟨hrep1, hrep2⟩ := hrep

    have e0v : elV [elV ul 0, elV ul 1, f i, (ccUh V [elV ul 1, elV ul 0, f i]).getD 3 0] 0
        = elV ul 0 := rfl
    have e1v : elV [elV ul 0, elV ul 1, f i, (ccUh V [elV ul 1, elV ul 0, f i]).getD 3 0] 1
        = elV ul 1 := rfl
    have hnnvl : ¬ nullSet (mcell4 V [elV ul 0, elV ul 1, f i,
        (ccUh V [elV ul 1, elV ul 0, f i]).getD 3 0]) := by
      rw [← hrep1]
      exact hnnuh
    have hwvl : mcell4 V [elV ul 0, elV ul 1, f i,
        (ccUh V [elV ul 1, elV ul 0, f i]).getD 3 0] ⊆
        wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)) := by
      rw [← hrep1, ← hcc]
      exact hA
    have hchi1 : 0 < chiMsb [elV ul 0, elV ul 1, f i] (f (i + 1)) :=
      LEAF_RANK4_CHI_MSB_ALT (V := V)
        (ul := [elV ul 0, elV ul 1, f i, (ccUh V [elV ul 1, elV ul 0, f i]).getD 3 0])
        (w0 := w0) (n := n) (f := f) (i := i) hp hs hrep2 (by rw [e0v, e1v]; exact hr) hnc hn
        hnnvl hwvl

    have hchi2 : 0 < chiMsb [elV ul 1, elV ul 0, f i]
        ((ccUh V [elV ul 1, elV ul 0, f i]).getD 3 0) :=
      K4_CHI_MSB_POS (V := V) (ul := [elV ul 1, elV ul 0, f i]) hp hs hlLb hk

    have hm := CC_CELL_WEDGE_MATCH_UH (V := V) (ul := ul) (u0 := elV ul 1) (u1 := elV ul 0)
      (w0 := w0) (n := n) (f := f) (i := i) (j := i) hp hs hr hnc hn hpair hA hk
    have hlast : f (i + 1) = f i → False := by
      intro hfi
      have haz : azim (elV ul 0) (elV ul 1) (f i) (f (i + 1)) = 0 := by
        rw [hfi]
        exact azim_self _ _ _
      have himod := (LEAF_RANK_AZIM_INJ V [elV ul 0, elV ul 1] w0 n f i (i + 1) hs hp hn0 hnc
        hr).1 haz
      exact MOD_INJ1_ALT_p25 hn0 (by omega) (by omega) i himod
    have hmem : (ccUh V [elV ul 1, elV ul 0, f i]).getD 3 0 ∈
        ({f i, f (i + 1)} : Set V3) := by
      have hx : (ccUh V [elV ul 1, elV ul 0, f i]).getD 3 0 ∈
          ({f i, (ccUh V [elV ul 1, elV ul 0, f i]).getD 3 0} : Set V3) :=
        Set.mem_insert_of_mem _ (Set.mem_singleton _)
      rw [hm] at hx
      exact hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with hu | hu
    ·
      have hmem2 : f (i + 1) ∈
          ({f i, (ccUh V [elV ul 1, elV ul 0, f i]).getD 3 0} : Set V3) := by
        have hx : f (i + 1) ∈ ({f i, f (i + 1)} : Set V3) :=
          Set.mem_insert_of_mem _ (Set.mem_singleton _)
        rw [← hm] at hx
        exact hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem2
      rcases hmem2 with h2' | h2'
      · exact hlast h2'
      · rw [hu] at h2'
        exact hlast h2'
    ·
      have hchi2' : 0 < chiMsb [elV ul 1, elV ul 0, f i] (f (i + 1)) := by
        rw [← hu]
        exact hchi2
      have hswap := chi_msb_swap_01 (elV ul 1) (elV ul 0) (f i) (f (i + 1))
      rw [hswap] at hchi2'
      linarith
  · exact hgoal

theorem K3_CC_WI_ALT (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hk : ccKe V [elV ul 0, elV ul 1, f i] = 3) :
    ccCell V [elV ul 0, elV ul 1, f i] ⊆
      wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)) := by

  rcases CC_CELL_SUBSET_WEDGE V ul (elV ul 0) (elV ul 1) w0 n f i hp hs hr hn rfl hnc with
    hgoal | hB
  · exact hgoal
  · exfalso
    have hn0 : n ≠ 0 := by omega
    have hper : periodic f n := LEAF_RANK_PERIODIC V [elV ul 0, elV ul 1] w0 n f hr
    have hmem : f i ∈ s_leaf V [elV ul 0, elV ul 1] :=
      LEAF_RANK_S_LEAF V [elV ul 0, elV ul 1] w0 n f i hr
    rw [S_LEAF_SET, Set.mem_setOf_eq] at hmem
    obtain ⟨-, hd⟩ := hmem
    rcases hd with hd | hd
    · have hd' : ccKe V [elV ul 0, elV ul 1, f i] = 4 := hd
      rw [hd'] at hk
      norm_num at hk
    · have hfpre : f (i + (n - 1) + 1) = f i := by
        rw [show i + (n - 1) + 1 = i + n - 1 + 1 from by omega]
        exact F_SUC_PRE hn0 hper i
      have h4s := K4_CC_WIM V ul w0 n f i hp hs hr hnc hn hd
      exact (WEDGE_UNIQUE_CC_CELL V ul w0 n f (i + (n - 1)) i hp hs hr hn hnc)
        ⟨by rw [hfpre]; exact hB, by rw [hfpre]; exact h4s⟩

theorem K3_CC_WIM_ALT (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hk : ccKe V [elV ul 1, elV ul 0, f i] = 3) :
    ccCell V [elV ul 1, elV ul 0, f i] ⊆
      wedgeGe (elV ul 0) (elV ul 1) (f (i + (n - 1))) (f i) := by

  have hpair : ({elV ul 1, elV ul 0} : Set V3) = {elV ul 0, elV ul 1} := by
    rw [Set.pair_comm]
  rcases CC_CELL_SUBSET_WEDGE V ul (elV ul 1) (elV ul 0) w0 n f i hp hs hr hn hpair hnc with
    hA | hgoal
  · exfalso
    have hmem : f i ∈ s_leaf V [elV ul 0, elV ul 1] :=
      LEAF_RANK_S_LEAF V [elV ul 0, elV ul 1] w0 n f i hr
    rw [S_LEAF_SET, Set.mem_setOf_eq] at hmem
    obtain ⟨-, hd⟩ := hmem
    rcases hd with hd | hd
    · have h4s := K4_CC_WI_ALT V ul w0 n f i hp hs hr hnc hn hd
      exact (WEDGE_UNIQUE_CC_CELL V ul w0 n f i i hp hs hr hn hnc) ⟨h4s, hA⟩
    · have hd' : ccKe V [elV ul 1, elV ul 0, f i] = 4 := hd
      rw [hd'] at hk
      norm_num at hk
  · exact hgoal

theorem NO_4CELL_IMP_K3 (V : Set V3) (W : Set V3) (ul : List V3) (w0 : V3) (n : ℕ)
    (f : ℕ → V3) (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0)
    (hW : W = wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) (hn : 1 < n)
    (hno4 : ¬ ∃ vl, barV V 3 vl ∧ {elV ul 0, elV ul 1} ∈ edgeX V (mcell4 V vl) ∧
      mcell4 V vl ⊆ W) :
    ccKe V [elV ul 1, elV ul 0, f (i + 1)] = 3 ∧
      ccKe V [elV ul 0, elV ul 1, f i] = 3 ∧
      ccCell V [elV ul 0, elV ul 1, f i] ⊆ W ∧
      ccCell V [elV ul 1, elV ul 0, f (i + 1)] ⊆ W ∧
      ccCell V [elV ul 0, elV ul 1, f i] ≠
        ccCell V [elV ul 1, elV ul 0, f (i + 1)] := by
  have hleafA : ∀ j : ℕ, leaf V [elV ul 0, elV ul 1, f j] := by
    intro j
    have hmem := LEAF_RANK_S_LEAF V [elV ul 0, elV ul 1] w0 n f j hr
    simp only [s_leaf, Set.mem_setOf_eq] at hmem
    exact hmem.1
  have hleafB : ∀ j : ℕ, leaf V [elV ul 1, elV ul 0, f j] := fun j =>
    (ZASUVOR hp hs (hleafA j)).1
  have hper : periodic f n := LEAF_RANK_PERIODIC V [elV ul 0, elV ul 1] w0 n f hr

  have hget3 : ∀ (a b c : V3), leaf V [a, b, c] →
      (ccUh V [a, b, c]).getD 0 0 = a ∧ (ccUh V [a, b, c]).getD 1 0 = b ∧
        (ccUh V [a, b, c]).getD 2 0 = c := by
    intro a b c hlf
    have htr : truncateSimplex 2 (ccUh V [a, b, c]) = [a, b, c] :=
      (Classical.choose_spec (cc_uh_exists V [a, b, c])) hp hs hlf |>.2.1
    have hlist := LIST_OF_CC_UH (V := V) (ul := [a, b, c]) hs hp hlf
    have htrI := htr
    rw [hlist, (TRUNCATE_SIMPLEX_EXPLICIT_2 _ _ _ _).2] at htrI
    obtain ⟨e0, e12⟩ := List.cons.inj htrI
    obtain ⟨e1, e2t⟩ := List.cons.inj e12
    obtain ⟨e2, -⟩ := List.cons.inj e2t
    exact ⟨e0, e1, e2⟩

  have hkey : ∀ (a b c : V3), leaf V [a, b, c] → ccKe V [a, b, c] = 4 →
      ({(ccUh V [a, b, c]).getD 0 0, (ccUh V [a, b, c]).getD 1 0} : Set V3)
        = {elV ul 0, elV ul 1} →
      ccCell V [a, b, c] ⊆ W → False := by
    intro a b c hlf hk4 hpair hsub
    have hcc : ccCell V [a, b, c] = mcell4 V (ccUh V [a, b, c]) := by
      show mcell (ccKe V [a, b, c]) V (ccUh V [a, b, c]) = _
      rw [hk4]
      simp [mcell]
    rw [hcc] at hsub
    have hst := STEM_EDGEX hp hs hlf
    rw [hcc] at hst
    rw [hpair] at hst
    exact hno4 ⟨ccUh V [a, b, c],
      (Classical.choose_spec (cc_uh_exists V [a, b, c])) hp hs hlf |>.1, hst, hsub⟩

  have hpairB : ({(ccUh V [elV ul 1, elV ul 0, f (i + 1)]).getD 0 0,
      (ccUh V [elV ul 1, elV ul 0, f (i + 1)]).getD 1 0} : Set V3)
      = {elV ul 0, elV ul 1} := by
    obtain ⟨g0, g1, -⟩ := hget3 _ _ _ (hleafB (i + 1))
    rw [g0, g1]
    ext q
    simp
    tauto
  have hpairA : ({(ccUh V [elV ul 0, elV ul 1, f i]).getD 0 0,
      (ccUh V [elV ul 0, elV ul 1, f i]).getD 1 0} : Set V3)
      = {elV ul 0, elV ul 1} := by
    obtain ⟨g0, g1, -⟩ := hget3 _ _ _ (hleafA i)
    rw [g0, g1]
  have hkB : ccKe V [elV ul 1, elV ul 0, f (i + 1)] = 3 := by
    rcases CC_KE_34 V [elV ul 1, elV ul 0, f (i + 1)] with hk | hk
    · exact hk
    · exfalso
      have hsub := K4_CC_WIM V ul w0 n f (i + 1) hp hs hr hnc hn hk
      rw [show (i + 1) + (n - 1) = i + n - 1 + 1 from by omega,
        F_SUC_PRE (by omega) hper i] at hsub
      refine hkey _ _ _ (hleafB (i + 1)) hk hpairB ?_
      rw [hW]
      exact hsub
  have hkA : ccKe V [elV ul 0, elV ul 1, f i] = 3 := by
    rcases CC_KE_34 V [elV ul 0, elV ul 1, f i] with hk | hk
    · exact hk
    · exfalso
      refine hkey _ _ _ (hleafA i) hk hpairA ?_
      rw [hW]
      exact K4_CC_WI_ALT V ul w0 n f i hp hs hr hnc hn hk
  refine ⟨hkB, hkA, ?_, ?_, ?_⟩
  · rw [hW]; exact K3_CC_WI_ALT V ul w0 n f i hp hs hr hnc hn hkA
  · rw [hW]
    have hsub := K3_CC_WIM_ALT V ul w0 n f (i + 1) hp hs hr hnc hn hkB
    rw [show (i + 1) + (n - 1) = i + n - 1 + 1 from by omega,
      F_SUC_PRE (by omega) hper i] at hsub
    exact hsub
  · intro heq
    obtain ⟨gA0, gA1, -⟩ := hget3 _ _ _ (hleafA i)
    obtain ⟨gB0, gB1, -⟩ := hget3 _ _ _ (hleafB (i + 1))
    have heq' := FUEIMOV_3 (V := V) (ul := [elV ul 0, elV ul 1, f i])
      (vl := [elV ul 1, elV ul 0, f (i + 1)]) hs hp (hleafA i) (hleafB (i + 1)) hkA
      (by rw [gA0, gA1, gB0, gB1]; ext q; simp; tauto) heq
    obtain ⟨h01, -⟩ := List.cons.inj heq'
    refine hnc ?_
    show Collinear ℝ ({elV ul 0, elV ul 1, w0} : Set V3)
    have hset : ({elV ul 0, elV ul 1, w0} : Set V3) = ({elV ul 1, w0} : Set V3) := by
      rw [h01]
      ext q
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hset]
    exact collinear_pair _ (elV ul 1) w0

/-- HOL `JSPEVYT`: a non-collinear triangle with `hl ≤ 1.34`, `dist u0 u1 ≥ 2*hminus`, and `dist u0 u2 ≥ 2` satisfies `dist u1 u2 < 2*hminus`. -/
theorem JSPEVYT_EXPLICIT (u0 u1 u2 : V3) (hnl : pack_nonlinear_non_ox3q1h)
    (hnc : ¬ Collinear3 u0 u1 u2) (hhl : hl [u0, u1, u2] ≤ 1.34)
    (h1 : 2 * hminus ≤ dist u0 u1) (h2 : 2 ≤ dist u0 u2) :
    dist u1 u2 < 2 * hminus := by
  have h01 : u0 ≠ u1 := ne₁₂_of_not_collinear hnc
  have h02 : u0 ≠ u2 := ne₁₃_of_not_collinear hnc
  have h12 : u1 ≠ u2 := ne₂₃_of_not_collinear hnc
  have haff : ¬ affineDependent ({u0, u1, u2} : Set V3) :=
    p25_not_affdep3 h01 h02 h12 hnc

  have hset : setOfList [u0, u1, u2] = ({u0, u1, u2} : Set V3) := by
    ext x; simp [setOfList]
  have hhlr : radV ({u0, u1, u2} : Set V3) ≤ 1.34 := by
    have h := hhl
    rw [hl, hset] at h
    exact h
  have heta : eta_y (dist u0 u1) (dist u0 u2) (dist u1 u2) ≤ 1.34 := by
    rw [← RADV_ETAY u0 u1 u2 hnc]
    exact hhlr

  have hmono01 : dist u0 u1 / 2 ≤ eta_y (dist u0 u1) (dist u0 u2) (dist u1 u2) := by
    have h := RADV_MONO ({u0, u1, u2} : Set V3) ({u0, u1} : Set V3) haff ?_ (by
      intro h
      have hmem : u0 ∈ ({u0, u1} : Set V3) := by simp
      rw [h] at hmem
      exact hmem)
    · rw [RADV2, RADV_ETAY u0 u1 u2 hnc] at h
      linarith
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      tauto
  have hmono02 : dist u0 u2 / 2 ≤ eta_y (dist u0 u1) (dist u0 u2) (dist u1 u2) := by
    have h := RADV_MONO ({u0, u1, u2} : Set V3) ({u0, u2} : Set V3) haff ?_ (by
      intro h
      have hmem : u0 ∈ ({u0, u2} : Set V3) := by simp
      rw [h] at hmem
      exact hmem)
    · rw [RADV2, RADV_ETAY u0 u1 u2 hnc] at h
      linarith
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      tauto
  have hmono12 : dist u1 u2 / 2 ≤ eta_y (dist u0 u1) (dist u0 u2) (dist u1 u2) := by
    have h := RADV_MONO ({u0, u1, u2} : Set V3) ({u1, u2} : Set V3) haff ?_ (by
      intro h
      have hmem : u1 ∈ ({u1, u2} : Set V3) := by simp
      rw [h] at hmem
      exact hmem)
    · rw [RADV2, RADV_ETAY u0 u1 u2 hnc] at h
      linarith
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      tauto

  have heta_nonneg : 0 ≤ eta_y (dist u0 u1) (dist u0 u2) (dist u1 u2) := by
    unfold eta_y etaY etaX
    exact Real.sqrt_nonneg _
  have hsqrt8 : (2.68 : ℝ) ≤ Real.sqrt 8 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.68)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hupper : ∀ x : ℝ, x / 2 ≤ eta_y (dist u0 u1) (dist u0 u2) (dist u1 u2) →
      x ≤ Real.sqrt 8 := by
    intro x hx
    linarith

  by_contra hcon
  push_neg at hcon
  have hbank := proj_bank_JSPEVYT hnl 1 1 1 (dist u0 u1) (dist u1 u2) (dist u0 u2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h1 (hupper _ hmono01) hcon (hupper _ hmono12) h2 (hupper _ hmono02)
  have hsym : eta_y (dist u0 u1) (dist u1 u2) (dist u0 u2)
      = eta_y (dist u0 u1) (dist u0 u2) (dist u1 u2) :=
    (mi_eta_y_sym (dist u0 u1) (dist u1 u2) (dist u0 u2)).2
  rw [hsym] at hbank
  have hsq : eta_y (dist u0 u1) (dist u0 u2) (dist u1 u2) ^ 2 ≤ 1.34 ^ 2 := by
    nlinarith
  linarith

theorem CELL_CLUSTER_ESTIMATE_REDUCE (V : Set V3) (hp : Packing V) (hs : saturated V)
    (hedge : ∀ u0 u1 : V3, u0 ≠ u1 → hminus ≤ hl [u0, u1] → hl [u0, u1] ≤ hplus →
      0 ≤ setSum {X | {u0, u1} ∈ edgeX V X ∧ X ∈ mcellSet V} fun X =>
        gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X) :
    cellClusterInequality V := by

  have _hp := hp
  have _hs := hs
  intro e
  show 0 ≤ setSum {X : Set V3 | e ∈ criticalEdgeX V X ∧ X ∈ mcellSet V}
    (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V e X)
  by_cases hempty : {X : Set V3 | e ∈ criticalEdgeX V X ∧ X ∈ mcellSet V} = ∅
  · rw [hempty]
    simp [setSum]
  · obtain ⟨X0, hX0⟩ := Set.nonempty_iff_ne_empty.2 hempty
    obtain ⟨hcrit0, -⟩ := hX0
    unfold criticalEdgeX at hcrit0
    obtain ⟨u, v, heq, hedge_uv, hlo, hhi⟩ := hcrit0

    rw [heq] at hedge_uv ⊢
    obtain ⟨a, b, heqab, -, -, hab⟩ := hedge_uv

    have huv : u ≠ v := by
      rintro rfl
      exact hab (by
        rcases Set.pair_eq_pair_iff.mp heqab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h1.symm.trans h2
        · exact h2.symm.trans h1)

    have hset : {X : Set V3 | {u, v} ∈ criticalEdgeX V X ∧ X ∈ mcellSet V}
        = {X : Set V3 | {u, v} ∈ edgeX V X ∧ X ∈ mcellSet V} := by
      ext X
      constructor
      · rintro ⟨hcrit, hmem⟩
        unfold criticalEdgeX at hcrit
        obtain ⟨u', v', -, hedge', -, -⟩ := hcrit
        exact ⟨hedge', hmem⟩
      · rintro ⟨hedge', hmem⟩
        refine ⟨?_, hmem⟩
        unfold criticalEdgeX
        exact ⟨u, v, rfl, hedge', hlo, hhi⟩
    rw [hset]
    exact hedge u v huv hlo hhi

theorem cc_card_data (V : Set V3) (f : ℕ → V3) (u0 u1 : V3) :
    cc_card_v11 (cc_data_v8 V f u0 u1) = Set.ncard (s_leaf V [u0, u1]) :=
  rfl

theorem cc_real_data (V : Set V3) (f : ℕ → V3) (u0 u1 : V3) :
    cc_azim_v11 (cc_data_v8 V f u0 u1) = azim_mcell V f u0 u1 ∧
      cc_gg_v11 (cc_data_v8 V f u0 u1) = gg_mcell V f u0 u1 ∧
        cc_gg3a_v11 (cc_data_v8 V f u0 u1) =
            (fun i => gammaX V (ccCell V [u0, u1, f i]) lmfun *
              criticalWeight V (ccCell V [u0, u1, f i])) ∧
          cc_gg3b_v11 (cc_data_v8 V f u0 u1) =
            (fun i => gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
              criticalWeight V (ccCell V [u1, u0, f (i + 1)])) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem cc_bool_data (V : Set V3) (f : ℕ → V3) (u0 u1 : V3) :
    cc_subcrit_v11 (cc_data_v8 V f u0 u1) =
        (fun i => dist (f i) (f (i + 1)) < 2 * hminus) ∧
      cc_crit_v11 (cc_data_v8 V f u0 u1) =
        (fun i => 2 * hminus ≤ dist (f i) (f (i + 1)) ∧
          dist (f i) (f (i + 1)) ≤ 2 * hplus) ∧
      cc_supercrit_v11 (cc_data_v8 V f u0 u1) =
        (fun i => 2 * hplus < dist (f i) (f (i + 1))) ∧
      cc_small_v11 (cc_data_v8 V f u0 u1) =
        (fun i => dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
      cc_small_eta_v11 (cc_data_v8 V f u0 u1) =
        (fun i => hl [u0, u1, f i] < 1.34) ∧
      cc_4cell_v11 (cc_data_v8 V f u0 u1) =
        (fun i => ∃ ul, barV V 3 ul ∧ {u0, u1} ∈ edgeX V (mcell4 V ul) ∧
          mcell4 V ul ⊆ wedgeGe u0 u1 (f i) (f (i + 1))) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cc_bool_model_data (V : Set V3) (f : ℕ → V3) (w0 : V3) (n : ℕ) (u0 u1 : V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V)
    (hs : saturated V) (hsize : HasSizeP25 (s_leaf V [u0, u1]) n)
    (h0 : u0 ∈ V) (h1 : u1 ∈ V) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    cc_bool_model_v11 (cc_data_v8 V f u0 u1) := by
  obtain ⟨hsub, hcrit, hsuper, hsmall, heta, h4c⟩ := cc_bool_data V f u0 u1
  have hcard : cc_card_v11 (cc_data_v8 V f u0 u1) = n := by
    rw [cc_card_data, hsize.2]
  have hper : ∀ i, f (i + n) = f i := hr.2.1
  have hcol : ∀ i, ¬ Collinear3 u0 u1 (f i) := fun i =>
    LEAF_RANK_COLLINEAR V [u0, u1] w0 n f i hp hs hr
  have hmV : ∀ i, f i ∈ V := fun i =>
    S_LEAF_SUBSET_PACKING V [u0, u1] hp hs
      (LEAF_RANK_S_LEAF V [u0, u1] w0 n f i hr)
  have hmhp : 2 * hminus ≤ 2 * hplus := by
    have h0lt : (1.26 : ℝ) < 1.3254 := by norm_num
    have hh : hminus < (1.26 : ℝ) := mi_hminus_lt_h0
    have hpl : hplus = 1.3254 := rfl
    rw [hpl]
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard]; omega
  · rw [hsub, hcard]
    intro i
    change (dist (f (i + n)) (f (i + n + 1)) < 2 * hminus) =
      (dist (f i) (f (i + 1)) < 2 * hminus)
    rw [show i + n + 1 = (i + 1) + n by omega, hper (i + 1), hper i]
  · rw [hcrit, hcard]
    intro i
    change (2 * hminus ≤ dist (f (i + n)) (f (i + n + 1)) ∧
        dist (f (i + n)) (f (i + n + 1)) ≤ 2 * hplus) =
      (2 * hminus ≤ dist (f i) (f (i + 1)) ∧
        dist (f i) (f (i + 1)) ≤ 2 * hplus)
    rw [show i + n + 1 = (i + 1) + n by omega, hper (i + 1), hper i]
  · rw [hsuper, hcard]
    intro i
    change (2 * hplus < dist (f (i + n)) (f (i + n + 1))) =
      (2 * hplus < dist (f i) (f (i + 1)))
    rw [show i + n + 1 = (i + 1) + n by omega, hper (i + 1), hper i]
  · rw [hsmall, hcard]
    intro i
    change (dist u0 (f (i + n)) < 2 * hminus ∧ dist u1 (f (i + n)) < 2 * hminus) =
      (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus)
    rw [hper i]
  · rw [heta, hcard]
    intro i
    change (hl [u0, u1, f (i + n)] < 1.34) = (hl [u0, u1, f i] < 1.34)
    rw [hper i]
  · rw [h4c, hcard]
    intro i
    change ((∃ ul, barV V 3 ul ∧ {u0, u1} ∈ edgeX V (mcell4 V ul) ∧
        mcell4 V ul ⊆ wedgeGe u0 u1 (f (i + n)) (f (i + n + 1))) : Prop) =
      (∃ ul, barV V 3 ul ∧ {u0, u1} ∈ edgeX V (mcell4 V ul) ∧
        mcell4 V ul ⊆ wedgeGe u0 u1 (f i) (f (i + 1)))
    rw [show i + n + 1 = (i + 1) + n by omega, hper (i + 1), hper i]
  · intro i
    rw [hcrit, hsuper]
    rintro ⟨⟨-, hle⟩, hgt⟩
    linarith
  · intro i
    rw [hcrit, hsub]
    rintro ⟨⟨hge, -⟩, hlt⟩
    linarith
  · intro i
    rw [hsuper, hsub]
    rintro ⟨hgt, hlt⟩
    linarith
  · intro i _
    rw [hsub, hcrit, hsuper]
    change (2 * hminus ≤ dist (f i) (f (i + 1)) ∧
        dist (f i) (f (i + 1)) ≤ 2 * hplus) ∨
      (dist (f i) (f (i + 1)) < 2 * hminus) ∨
      (2 * hplus < dist (f i) (f (i + 1)))
    by_cases hlt : dist (f i) (f (i + 1)) < 2 * hminus
    · exact Or.inr (Or.inl hlt)
    · push_neg at hlt
      by_cases hle : dist (f i) (f (i + 1)) ≤ 2 * hplus
      · exact Or.inl ⟨hlt, hle⟩
      · exact Or.inr (Or.inr (lt_of_not_ge hle))
  · intro i hse
    rw [heta] at hse
    rw [hsmall]
    have hnci : ¬ Collinear3 u0 u1 (f i) := hcol i
    have hfiV : f i ∈ V := hmV i
    have hne0i : u0 ≠ f i := ne₁₃_of_not_collinear hnci
    have hne1i : u1 ≠ f i := ne₂₃_of_not_collinear hnci
    have hd0i : 2 ≤ dist u0 (f i) := Packing.dist_ge_two hp h0 hfiV hne0i
    have hd1i : 2 ≤ dist u1 (f i) := Packing.dist_ge_two hp h1 hfiV hne1i
    have hle01 : hl [u0, u1, f i] ≤ 1.34 := le_of_lt hse
    rcases le_total (dist u0 (f i)) (dist u1 (f i)) with hle | hge
    · have hfar := JSPEVYT_EXPLICIT u0 u1 (f i) hnl hnci hle01 hcey.1 hd0i
      exact ⟨lt_of_le_of_lt hle hfar, hfar⟩
    · have hnci' : ¬ Collinear3 u1 u0 (f i) := by
        intro h
        exact hnci (by
          show Collinear ℝ ({u0, u1, f i} : Set V3)
          have h' : Collinear ℝ ({u1, u0, f i} : Set V3) := h
          have hset : ({u1, u0, f i} : Set V3) = ({u0, u1, f i} : Set V3) := by
            ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          rwa [hset] at h')
      have hhl' : hl [u1, u0, f i] ≤ 1.34 := by
        have hset : setOfList [u1, u0, f i] = setOfList [u0, u1, f i] := by
          ext x; simp [setOfList, or_comm, or_left_comm]
        have h1r : radV (setOfList [u0, u1, f i]) ≤ 1.34 := by
          have h := hle01
          rw [hl] at h
          exact h
        have h2r : radV (setOfList [u1, u0, f i]) ≤ 1.34 := by
          rw [hset]
          exact h1r
        rw [hl]
        exact h2r
      have hcey1 : 2 * hminus ≤ dist u1 u0 := by rw [dist_comm]; exact hcey.1
      have hfar := JSPEVYT_EXPLICIT u1 u0 (f i) hnl hnci' hhl' hcey1 hd1i
      exact ⟨hfar, lt_of_le_of_lt hge hfar⟩

theorem cc_prep_model_data (V : Set V3) (f : ℕ → V3) (w0 : V3) (n : ℕ) (u0 u1 : V3)
    (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hnc : ¬ Collinear3 u0 u1 w0) (hr : leaf_rank V [u0, u1] w0 n f) :
    cc_bool_prep_v11 (cc_data_v8 V f u0 u1) := by

  intro i hqy
  rw [cc_qy_v11] at hqy ⊢
  have hn0 : n ≠ 0 := by omega
  have hper : periodic f n := LEAF_RANK_PERIODIC V [u0, u1] w0 n f hr

  have hget : ∀ (a b c : V3), leaf V [a, b, c] →
      (ccUh V [a, b, c]).getD 0 0 = a ∧ (ccUh V [a, b, c]).getD 1 0 = b := by
    intro a b c hlf
    obtain ⟨e0, e1, -⟩ := EL_CC_UH (V := V) (ul := [a, b, c]) hp hs hlf
    exact ⟨by simpa using e0, by simpa using e1⟩
  have hnext : cc_4 V u0 u1 f (i + 1) := by
    have hleaf : leaf V [u0, u1, f (i + 1)] :=
      s_leaf_leaf V [u0, u1] (f (i + 1))
        (LEAF_RANK_S_LEAF V [u0, u1] w0 n f (i + 1) hr)
    rcases CC_KE_34 V [u0, u1, f (i + 1)] with hk3 | hk4
    ·
      exfalso
      have hmem' : f (i + 1) ∈ s_leaf V [u1, u0] := by
        rw [S_LEAF_SYM V u0 u1 hp hs]
        exact LEAF_RANK_S_LEAF V [u0, u1] w0 n f (i + 1) hr
      rw [S_LEAF_SET, Set.mem_setOf_eq] at hmem'
      obtain ⟨hleaf', hd⟩ := hmem'
      have hk4b : ccKe V [u1, u0, f (i + 1)] = 4 := by
        rcases hd with h4 | h4
        · exact h4
        · have h3 : ccKe V [u0, u1, f (i + 1)] = 4 := h4
          rw [h3] at hk3
          norm_num at hk3
      have hbar' : barV V 3 (ccUh V [u1, u0, f (i + 1)]) :=
        ((Classical.choose_spec (cc_uh_exists V [u1, u0, f (i + 1)])) hp hs hleaf').1
      have hcc' : ccCell V [u1, u0, f (i + 1)] =
          mcell4 V (ccUh V [u1, u0, f (i + 1)]) := by
        show mcell (ccKe V [u1, u0, f (i + 1)]) V (ccUh V [u1, u0, f (i + 1)]) = _
        rw [hk4b]
        simp [mcell]
      have hfpre : f ((i + 1) + (n - 1)) = f i := by
        rw [show (i + 1) + (n - 1) = i + n - 1 + 1 from by omega]
        exact F_SUC_PRE hn0 hper i
      have hsub' := K4_CC_WIM V [u0, u1] w0 n f (i + 1) hp hs hr hnc hn hk4b
      have hsubM : mcell4 V (ccUh V [u1, u0, f (i + 1)]) ⊆
          wedgeGe u0 u1 (f i) (f (i + 1)) := by
        rw [hfpre] at hsub'
        rw [← hcc']
        exact hsub'
      have hleaf'' : leaf V [u1, u0, f (i + 1)] := hleaf'
      have hstem' := STEM_EDGEX hp hs hleaf''
      rw [hcc'] at hstem'
      obtain ⟨g0, g1⟩ := hget u1 u0 (f (i + 1)) hleaf''
      rw [g0, g1] at hstem'
      rw [Set.pair_comm] at hstem'
      exact hqy ⟨ccUh V [u1, u0, f (i + 1)], hbar', hstem', hsubM⟩
    ·
      have hbar : barV V 3 (ccUh V [u0, u1, f (i + 1)]) :=
        ((Classical.choose_spec (cc_uh_exists V [u0, u1, f (i + 1)])) hp hs hleaf).1
      have hcc : ccCell V [u0, u1, f (i + 1)] =
          mcell4 V (ccUh V [u0, u1, f (i + 1)]) := by
        show mcell (ccKe V [u0, u1, f (i + 1)]) V (ccUh V [u0, u1, f (i + 1)]) = _
        rw [hk4]
        simp [mcell]
      have hstem := STEM_EDGEX hp hs hleaf
      rw [hcc] at hstem
      obtain ⟨g0, g1⟩ := hget u0 u1 (f (i + 1)) hleaf
      rw [g0, g1] at hstem
      have hsub : mcell4 V (ccUh V [u0, u1, f (i + 1)]) ⊆
          wedgeGe u0 u1 (f (i + 1)) (f (i + 1 + 1)) := by
        have h := K4_CC_WI_ALT V [u0, u1] w0 n f (i + 1) hp hs hr hnc hn hk4
        have h1 : ccCell V [u0, u1, f (i + 1)] ⊆
            wedgeGe u0 u1 (f (i + 1)) (f (i + 1 + 1)) := h
        rw [hcc] at h1
        exact h1
      exact ⟨ccUh V [u0, u1, f (i + 1)], hbar, hstem, hsub⟩
  intro h
  exact h hnext

theorem LEAF_DOMAIN (V : Set V3) (ul : List V3) (hs : saturated V) (hp : Packing V)
    (hl' : leaf V ul) :
    ¬ Collinear3 (elV ul 0) (elV ul 1) (elV ul 2) ∧
      2 ≤ dist (elV ul 1) (elV ul 2) ∧ 2 ≤ dist (elV ul 0) (elV ul 2) ∧
      2 ≤ dist (elV ul 0) (elV ul 1) ∧
      dist (elV ul 1) (elV ul 2) < 2 * Real.sqrt 2 ∧
      dist (elV ul 0) (elV ul 2) < 2 * Real.sqrt 2 ∧
      dist (elV ul 0) (elV ul 1) < 2 * Real.sqrt 2 ∧
      eta_y (dist (elV ul 0) (elV ul 1)) (dist (elV ul 0) (elV ul 2))
          (dist (elV ul 1) (elV ul 2)) < Real.sqrt 2 := by
  have h3 : ul.length = 3 := hl'.1.1
  rcases ul with _ | ⟨a, t⟩
  · simp at h3
  rcases t with _ | ⟨b, t⟩
  · simp at h3
  rcases t with _ | ⟨c, t⟩
  · simp at h3
  cases t with
  | nil =>

    have hget : [a, b, c][0]! = a ∧ [a, b, c][1]! = b ∧ [a, b, c][2]! = c := by simp
    obtain ⟨e0, e1, e2⟩ := hget
    have hgetD : elV [a, b, c] 0 = a ∧ elV [a, b, c] 1 = b ∧ elV [a, b, c] 2 = c := by
      simp [elV]
    obtain ⟨d0, d1, d2⟩ := hgetD
    rw [d0, d1, d2]
    have hnc : ¬ Collinear3 a b c := fun hcol =>
      GBEWYFX hp hs hl' (by rw [e0, e1, e2]; exact hcol)
    have hset : setOfList [a, b, c] = ({a, b, c} : Set V3) := by
      ext q; simp [setOfList]
    have hrad : radV ({a, b, c} : Set V3) < Real.sqrt 2 := by
      have h2 : hl [a, b, c] < Real.sqrt 2 := hl'.2
      rw [hl, hset] at h2
      exact h2

    have hab : a ≠ b := by
      intro he
      refine hnc (show Collinear ℝ ({a, b, c} : Set V3) from ?_)
      have hset' : ({a, b, c} : Set V3) = ({b, c} : Set V3) := by
        rw [he]; ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hset']; exact collinear_pair _ b c
    have hac : a ≠ c := by
      intro he
      refine hnc (show Collinear ℝ ({a, b, c} : Set V3) from ?_)
      have hset' : ({a, b, c} : Set V3) = ({b, c} : Set V3) := by
        rw [he]; ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hset']; exact collinear_pair _ b c
    have hbc : b ≠ c := by
      intro he
      refine hnc (show Collinear ℝ ({a, b, c} : Set V3) from ?_)
      have hset' : ({a, b, c} : Set V3) = ({a, c} : Set V3) := by
        rw [he]; ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hset']; exact collinear_pair _ a c

    have haff : ¬ affineDependent ({a, b, c} : Set V3) := p25_not_affdep3 hab hac hbc hnc
    have dp0 := OAPVION2_concl ({a, b, c} : Set V3) haff a (by simp)
    have dp1 := OAPVION2_concl ({a, b, c} : Set V3) haff b (by simp)
    have dp2 := OAPVION2_concl ({a, b, c} : Set V3) haff c (by simp)
    have f0 : dist a (circumcenter ({a, b, c} : Set V3)) = radV ({a, b, c} : Set V3) := by
      rw [dist_comm a (circumcenter ({a, b, c} : Set V3))]; exact dp0.symm
    have f1 : dist b (circumcenter ({a, b, c} : Set V3)) = radV ({a, b, c} : Set V3) := by
      rw [dist_comm b (circumcenter ({a, b, c} : Set V3))]; exact dp1.symm
    have g1 : dist (circumcenter ({a, b, c} : Set V3)) b = radV ({a, b, c} : Set V3) :=
      dp1.symm
    have g2 : dist (circumcenter ({a, b, c} : Set V3)) c = radV ({a, b, c} : Set V3) :=
      dp2.symm
    have tbc : dist b c ≤ dist b (circumcenter ({a, b, c} : Set V3)) +
        dist (circumcenter ({a, b, c} : Set V3)) c :=
      dist_triangle b (circumcenter ({a, b, c} : Set V3)) c
    have tac : dist a c ≤ dist a (circumcenter ({a, b, c} : Set V3)) +
        dist (circumcenter ({a, b, c} : Set V3)) c :=
      dist_triangle a (circumcenter ({a, b, c} : Set V3)) c
    have tab : dist a b ≤ dist a (circumcenter ({a, b, c} : Set V3)) +
        dist (circumcenter ({a, b, c} : Set V3)) b :=
      dist_triangle a (circumcenter ({a, b, c} : Set V3)) b
    rw [f1, g2] at tbc
    rw [f0, g2] at tac
    rw [f0, g1] at tab
    have bc : dist b c < 2 * Real.sqrt 2 := by linarith
    have ac : dist a c < 2 * Real.sqrt 2 := by linarith
    have ab : dist a b < 2 * Real.sqrt 2 := by linarith

    have hsub : setOfList [a, b, c] ⊆ V := BARV_SUBSET V 2 [a, b, c] hl'.1
    have hmemV : ∀ p ∈ ({a, b, c} : Set V3), p ∈ V := by
      intro p hp'
      rw [← hset] at hp'
      exact hsub hp'
    refine ⟨hnc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hp.dist_ge_two (hmemV b (by simp)) (hmemV c (by simp)) hbc
    · exact hp.dist_ge_two (hmemV a (by simp)) (hmemV c (by simp)) hac
    · exact hp.dist_ge_two (hmemV a (by simp)) (hmemV b (by simp)) hab
    · exact bc
    · exact ac
    · exact ab
    · rw [← RADV_ETAY a b c hnc]; exact hrad
  | cons d t' => simp at h3

theorem CELL_CLUSTER_N_LE_1 (V : Set V3) (u0 u1 : V3) (hnl : pack_nonlinear_non_ox3q1h)
    (hp : Packing V) (hs : saturated V) (hlo : hminus ≤ hl [u0, u1])
    (hhi : hl [u0, u1] ≤ hplus) (hcard : Set.ncard (s_leaf V [u0, u1]) ≤ 1) :
    0 ≤ setSum {X | {u0, u1} ∈ edgeX V X ∧ X ∈ mcellSet V} fun X =>
      gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X := by
  classical

  have hsum_nonneg : ∀ (s : Set (Set V3)) (g : Set V3 → ℝ),
      (∀ X ∈ s, 0 ≤ g X) → 0 ≤ setSum s g := by
    intro s g hg
    by_cases hfin : s.Finite
    · unfold setSum
      rw [dif_pos hfin]
      exact Finset.sum_nonneg fun x hx => hg x (hfin.mem_toFinset.mp hx)
    · unfold setSum
      rw [dif_neg hfin]
  by_cases h4 : ∃ ul : List V3, barV V 3 ul ∧ {u0, u1} ∈ edgeX V (mcell4 V ul)
  ·
    obtain ⟨ul, hb, he4⟩ := h4
    exfalso
    have hnn : ¬ nullSet (mcell4 V ul) := by
      intro hnull
      obtain ⟨a, b, -, ha, -, -⟩ := he4
      rw [VX, if_pos hnull] at ha
      exact ha
    obtain ⟨vl, hbvl, hu0, hu1, heq4⟩ := MCELL4_EDGE_FIRST hs hp hb he4
    have hnn' : ¬ nullSet (mcell4 V vl) := by
      intro hnull
      exact hnn (by rw [heq4]; exact hnull)
    have h2 := S_LEAF_CARD2 V vl hp hs hbvl hnn'
    have hv0 : elV vl 0 = u0 := by
      show vl.getD 0 0 = u0
      exact hu0.symm
    have hv1 : elV vl 1 = u1 := by
      show vl.getD 1 0 = u1
      exact hu1.symm
    rw [hv0, hv1] at h2
    omega
  ·
    refine hsum_nonneg _ _ ?_
    intro X hX
    obtain ⟨hXedge, hXmem⟩ := hX
    obtain ⟨i, ul, hXeq, hb⟩ := hXmem
    have hnnX : ¬ nullSet X := by
      intro hnull
      obtain ⟨a, b, -, ha, -, -⟩ := hXedge
      rw [hXeq] at hnull ha
      rw [VX, if_pos hnull] at ha
      exact ha
    have hi4 : i ≤ 4 := by
      by_contra hgt
      push Not at hgt
      exfalso
      apply h4
      refine ⟨ul, hb, ?_⟩
      have hm4 : mcell i V ul = mcell4 V ul := by
        unfold mcell
        rw [if_neg (by omega : ¬ i = 0), if_neg (by omega : ¬ i = 1),
          if_neg (by omega : ¬ i = 2), if_neg (by omega : ¬ i = 3)]
      rw [hXeq, hm4] at hXedge
      exact hXedge
    interval_cases i
    · exfalso
      have hempty := BumpP4.EDGE_IMP_K2 V ul 0 hs hp hb (by omega)
      rw [hXeq, hempty] at hXedge
      exact hXedge
    · exfalso
      have hempty := BumpP4.EDGE_IMP_K2 V ul 1 hs hp hb (by omega)
      rw [hXeq, hempty] at hXedge
      exact hXedge
    · have hg := TSKAJXY_2 V X ul hnl hs hp hb hXeq
      have he : ({u0, u1} : Set V3) ∈ criticalEdgeX V X := by
        unfold criticalEdgeX
        exact ⟨u0, u1, rfl, hXedge, hlo, hhi⟩
      exact GAMMAX_NO_BETA V ul X {u0, u1} 2 hp hs hb hXeq hnnX (by omega) he hg
    · have hg := TSKAJXY_3 V X ul hnl hs hp hb hXeq hnnX
      have he : ({u0, u1} : Set V3) ∈ criticalEdgeX V X := by
        unfold criticalEdgeX
        exact ⟨u0, u1, rfl, hXedge, hlo, hhi⟩
      exact GAMMAX_NO_BETA V ul X {u0, u1} 3 hp hs hb hXeq hnnX (by omega) he hg
    · exfalso
      apply h4
      rw [hXeq] at hXedge
      exact ⟨ul, hb, hXedge⟩

theorem NOT_COPLANAR_AFF_3 (s : Set V3) (hnc : ¬ Coplanar s) :
    affDim s = 3 := by
  by_contra hne
  have hsne : s ≠ ∅ := by
    intro he
    rw [he] at hnc
    exact hnc coplanar_empty
  have haff : affDim s = ((Module.finrank ℝ (vectorSpan ℝ s) : ℕ) : ℤ) := by
    rw [affDim, if_neg hsne]
  have hcast : ((Module.finrank ℝ (vectorSpan ℝ s) : ℕ) : ℤ) ≠ 3 := by
    rw [← haff]; exact hne
  have hle : Module.finrank ℝ (vectorSpan ℝ s) ≤ 3 := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (vectorSpan ℝ s)
  have hlt : Module.finrank ℝ (vectorSpan ℝ s) < 3 := by omega
  obtain ⟨v1, v2, hspan⟩ : ∃ v1 v2 : V3,
      (vectorSpan ℝ s : Submodule ℝ V3) ≤ Submodule.span ℝ ({v1, v2} : Set V3) := by
    by_cases h2 : Module.finrank ℝ (vectorSpan ℝ s) = 2
    · have hb : Module.Basis (Fin 2) ℝ ↥(vectorSpan ℝ s) :=
        Module.finBasisOfFinrankEq ℝ (vectorSpan ℝ s) h2
      refine ⟨(hb 0 : V3), (hb 1 : V3), ?_⟩
      intro w hw
      have hwspan : (⟨w, hw⟩ : ↥(vectorSpan ℝ s)) ∈
          (Submodule.span ℝ (Set.range hb) :
            Submodule ℝ ↥(vectorSpan ℝ s)) := by
        rw [Module.Basis.span_eq]
        exact Submodule.mem_top
      have hrng : Set.range hb ⊆
          ({(hb 0 : ↥(vectorSpan ℝ s)), (hb 1 : ↥(vectorSpan ℝ s))} :
            Set ↥(vectorSpan ℝ s)) := by
        intro y hy
        obtain ⟨i, rfl⟩ := hy
        fin_cases i
        · simp
        · simp
      have hwpairW : (⟨w, hw⟩ : ↥(vectorSpan ℝ s)) ∈
          (Submodule.span ℝ ({(hb 0 : ↥(vectorSpan ℝ s)), (hb 1 : ↥(vectorSpan ℝ s))} :
            Set ↥(vectorSpan ℝ s))) := Submodule.span_mono hrng hwspan
      obtain ⟨r, t, hrt⟩ := Submodule.mem_span_pair.mp hwpairW
      refine Submodule.mem_span_pair.mpr ⟨r, t, ?_⟩
      exact congrArg (fun x : ↥(vectorSpan ℝ s) => (x : V3)) hrt
    · have h1 : Module.finrank ℝ (vectorSpan ℝ s) ≤ 1 := by omega
      obtain ⟨v, hv⟩ := (finrank_le_one_iff (K := ℝ) (V := ↥(vectorSpan ℝ s))).mp h1
      refine ⟨(v : V3), 0, fun w hw => ?_⟩
      obtain ⟨c, hc⟩ := hv ⟨w, hw⟩
      refine Submodule.mem_span_pair.mpr ⟨c, 0, ?_⟩
      rw [zero_smul, add_zero]
      have hcoe : ((c • v : ↥(vectorSpan ℝ s)) : V3)
          = (c : ℝ) • ((v : V3)) := rfl
      rw [← hcoe, hc]
  obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hsne
  refine absurd ?_ hnc
  refine ⟨p, p + v1, p + v2, ?_⟩
  intro q hq
  have hqp : q -ᵥ p ∈ (vectorSpan ℝ s) := by
    have hvd := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ s hq)
      (subset_affineSpan ℝ s hp)
    rwa [direction_affineSpan] at hvd
  have hdir : Submodule.span ℝ ({v1, v2} : Set V3) ≤
      (affineSpan ℝ ({p, p + v1, p + v2} : Set V3)).direction := by
    rw [direction_affineSpan,
      vectorSpan_eq_span_vsub_set_right ℝ (show p ∈ ({p, p + v1, p + v2} : Set V3) from by simp)]
    refine Submodule.span_mono ?_
    intro z hz
    rcases Set.mem_insert_iff.mp hz with hz1 | hz1
    · rw [hz1]
      exact ⟨p + v1, by simp, by simp⟩
    · rw [Set.mem_singleton_iff.mp hz1]
      exact ⟨p + v2, by simp, by simp⟩
  rw [show (q : V3) = (q -ᵥ p) +ᵥ p from (vsub_vadd ..).symm]
  exact AffineSubspace.vadd_mem_of_mem_direction (hdir (hspan hqp))
    (mem_affineSpan ℝ (by simp : p ∈ ({p, p + v1, p + v2} : Set V3)))

theorem LEAF_RANK_LEAF (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hr : leaf_rank V [u0, u1] w0 n f) : leaf V [u0, u1, f i] := by
  have h := LEAF_RANK_S_LEAF V [u0, u1] w0 n f i hr
  exact h.1

end Kepler.Text
