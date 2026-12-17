/-
Kepler.Text.Packing.Grutoti.Capstone — Edge-cell measure cover, per-cell volume package
(`grutoti_edge_cap_package`), and `GRUTOTI` capstone theorem.
-/

module

public import Kepler.Text.Packing.Grutoti.PivotCell

@[expose] public section

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

private theorem p23_grutoti_rconeGt_measurable (v w : V3) (a : ℝ) :
    MeasurableSet (rconeGt v w a) := by
  have hcdot : Continuous fun x : V3 => (x - v) ⬝ᵥ (w - v) := by
    have h : Continuous fun x : V3 => inner ℝ (x - v) (w - v) :=
      (continuous_id.sub continuous_const).inner continuous_const
    have heq : (fun x : V3 => inner ℝ (x - v) (w - v)) =
        fun x : V3 => (x - v) ⬝ᵥ (w - v) := by
      funext x; exact inner_eq_dot (x - v) (w - v)
    rw [← heq]; exact h
  have hcont : Continuous fun x : V3 =>
      (x - v) ⬝ᵥ (w - v) - (dist x v * dist w v * a) :=
    hcdot.sub (by fun_prop)
  have hset : rconeGt v w a =
      (fun x : V3 => (x - v) ⬝ᵥ (w - v) - (dist x v * dist w v * a)) ⁻¹' (Set.Ioi 0) := by
    ext x
    simp only [rconeGt, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ioi, sub_pos]
  rw [hset]
  exact ((isOpen_Ioi).preimage hcont).measurableSet

private theorem p23_grutotiConicCap_measurable (v0 v1 : V3) (r a : ℝ) :
    MeasurableSet (grutotiConicCap v0 v1 r a) :=
  (Metric.isClosed_closedBall).measurableSet.inter (p23_grutoti_rconeGt_measurable v0 v1 a)

private theorem p23_grutoti_edge_cap_measurable (V : Set V3) (u0 u1 : V3) (e : Set V3)
    (r d : ℝ) (hs : saturated V) (hp : Packing V) :
    ∀ X ∈ grutotiEdgeCells V e, MeasurableSet (X ∩ grutotiConicCap u0 u1 r d) := by
  intro X hX
  obtain ⟨hXm, -⟩ := Set.mem_setOf_eq.mp hX
  obtain ⟨i, ul, hXeq, hbarul⟩ := Set.mem_setOf_eq.mp hXm
  rw [hXeq]
  exact (MEASURABLE_MCELL V ul i hs hp hbarul).inter
    (p23_grutotiConicCap_measurable u0 u1 r d)

private theorem p23_grutoti_edge_pairwise_null (V : Set V3) (u0 u1 : V3) (e : Set V3)
    (r d : ℝ) (hs : saturated V) (hp : Packing V) :
    ∀ X ∈ grutotiEdgeCells V e, ∀ Y ∈ grutotiEdgeCells V e, X ≠ Y →
      volume ((X ∩ grutotiConicCap u0 u1 r d) ∩
        (Y ∩ grutotiConicCap u0 u1 r d)) = 0 := by
  intro X hX Y hY hXY
  obtain ⟨hXm, -⟩ := Set.mem_setOf_eq.mp hX
  obtain ⟨hYm, -⟩ := Set.mem_setOf_eq.mp hY
  obtain ⟨i, ul, hXeq, hbarul⟩ := Set.mem_setOf_eq.mp hXm
  obtain ⟨j, vl, hYeq, hbarvl⟩ := Set.mem_setOf_eq.mp hYm
  have hredX : X = mcell (min i 4) V ul := by rw [hXeq, p23_mcell_reduce]
  have hredY : Y = mcell (min j 4) V vl := by rw [hYeq, p23_mcell_reduce]
  by_cases h0 : volume (X ∩ Y) = 0
  · exact measure_mono_null (fun z hz => Set.mem_inter hz.1.1 hz.2.1) h0
  · have hne : ¬ nullSet (X ∩ Y) := h0
    have hmem45 : ∀ n : ℕ, n ≤ 4 → n ∈ ({0, 1, 2, 3, 4} : Set ℕ) := by
      intro n hn; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
    have hpos : ¬ nullSet (mcell (min i 4) V ul ∩ mcell (min j 4) V vl) := by
      rw [← hredX, ← hredY]; exact hne
    obtain ⟨-, hcell⟩ := AJRIPQN V ul vl (min i 4) (min j 4) hs hp hbarul hbarvl
      (hmem45 _ (Nat.min_le_right i 4)) (hmem45 _ (Nat.min_le_right j 4)) hpos
    exact absurd (show X = Y from by rw [hredX, hredY, hcell]) hXY

private theorem p23_grutoti_edge_vol_ne_top (V : Set V3) (u0 u1 : V3) (e : Set V3)
    (r d : ℝ) (hr1 : r ≤ 1) :
    ∀ X ∈ grutotiEdgeCells V e, volume (X ∩ grutotiConicCap u0 u1 r d) ≠ ⊤ := by
  intro X _
  exact ne_of_lt (lt_of_le_of_lt (measure_mono fun z hz =>
    Metric.closedBall_subset_closedBall hr1
      (grutoti_cap_subset_closedBall u0 u1 r d hz.2)) measure_closedBall_lt_top)

private theorem p23_vx_forward_bridge (V : Set V3) (vl : List V3) (k : ℕ) (X : Set V3)
    (u0 u1 : V3) (hs : saturated V) (hp : Packing V) (hb : barV V 3 vl)
    (hk : 2 ≤ k) (hk4 : k ≤ 4) (hX : X = mcell k V vl) (hnull : ¬ nullSet X)
    (htr : truncateSimplex 1 vl = [u0, u1]) :
    u0 ∈ VX V X ∧ u1 ∈ VX V X := by
  have hvlen : vl.length = 4 := hb.1
  have hXne : X ≠ ∅ := fun he =>
    hnull (by rw [nullSet, he]; exact MeasureTheory.measure_empty)
  have hvx : VX V X = V ∩ X := HDTFNFZ (v := 0) hs hp hb hX hnull
  have hint : V ∩ X = setOfList (truncateSimplex (k - 1) vl) := by
    rw [hX]
    exact LEPJBDJ V vl k hs hp hb (by omega) hk4 (fun h0 => hXne (hX.trans h0))
  rw [hvx, hint]
  have htrw : truncateSimplex 1 (truncateSimplex (k - 1) vl) = [u0, u1] := by
    rw [TRUNCATE_TRUNCATE_SIMPLEX vl 1 (k - 1) (by omega) (by omega)]; exact htr
  have h12 : 1 + 1 ≤ (truncateSimplex (k - 1) vl).length := by
    have := (p23_trunc_init_len (k - 1) vl (by omega)).2; omega
  obtain ⟨t, ht⟩ := (p23_trunc_init_len 1 (truncateSimplex (k - 1) vl) h12).1
  rw [htrw] at ht
  exact ⟨by show u0 ∈ truncateSimplex (k - 1) vl; rw [ht]; simp,
    by show u1 ∈ truncateSimplex (k - 1) vl; rw [ht]; simp⟩

private theorem p23_vx_forward_bridge_cell (V : Set V3) (vl : List V3) (k : ℕ)
    (X : Set V3) (u0 u1 : V3) (hs : saturated V) (hp : Packing V) (hb : barV V 3 vl)
    (hk : 2 ≤ k) (hk4 : k ≤ 4) (hX : X = mcell k V vl) (hnull : ¬ nullSet X)
    (hne : u0 ≠ u1) (htr : truncateSimplex 1 vl = [u0, u1]) :
    X ∈ grutotiEdgeCells V {u0, u1} := by
  obtain ⟨h0, h1⟩ := p23_vx_forward_bridge V vl k X u0 u1 hs hp hb hk hk4 hX hnull htr
  exact ⟨⟨k, vl, hX, hb⟩, ⟨u0, u1, rfl, h0, h1, hne⟩⟩

/-- Measure-zero cover of the conic cap `D` by the edge-cell traces `X ∩ D`. -/
private theorem p23_grutoti_cap_sdiff_null (V : Set V3) (u0 u1 : V3) (e : Set V3)
    (r d : ℝ) (hs : saturated V) (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V)
    (hne : u0 ≠ u1) (hhl : hl [u0, u1] < Real.sqrt 2) (he : e = {u0, u1})
    (hr1 : r ≤ 1)
    (hcovW : ∃ c : ℝ, c ≤ d ∧
      (∀ x : V3, x ∈ rconeGt u0 u1 c → affGeAlt {u0} (voronoiList V [u0, u1]) x) ∧
      (∀ x : V3, x ∈ rconeGt u0 u1 c →
        x ∈ rconeGt u0 u1 (hl [u0, u1] / Real.sqrt 2))) :
    volume (grutotiConicCap u0 u1 r d \
        ⋃₀ ((fun X => X ∩ grutotiConicCap u0 u1 r d) '' grutotiEdgeCells V e)) = 0 := by
  classical
  obtain ⟨c, hcd, hcW, hcHl⟩ := hcovW
  have hbar := grutoti_barV V u0 u1 hs hp hu0 hu1 hne hhl
  set D := grutotiConicCap u0 u1 r d
  set T := ⋃₀ ((fun X => X ∩ D) '' grutotiEdgeCells V e)
  have hDball : D ⊆ Metric.closedBall u0 1 := fun z hz =>
    Metric.closedBall_subset_closedBall hr1 (grutoti_cap_subset_closedBall u0 u1 r d hz)
  have hDconeC : D ⊆ rconeGt u0 u1 c := grutoti_cap_rcone_mono u0 u1 r c d hcd
  have hrogers : Metric.ball u0 1 ∩ rconeGt u0 u1 c ⊆
      ⋃₀ {rogers V vl | vl ∈ p23Fam V u0 u1} :=
    p23_C_sub_rogers V u0 u1 hp hu0 hu1 hne hhl hs hbar c hcW
  set F := ⋃ i ∈ (Set.Iic 4 : Set ℕ), (fun vl : List V3 => mcell i V vl) '' p23Fam V u0 u1
  have hFfin : F.Finite :=
    Set.Finite.biUnion (Set.finite_Iic 4)
      (fun i _ => Set.Finite.image _ (p23_family_finite V u0 u1 hp hs))
  set Fnull := {X : Set V3 | X ∈ F ∧ nullSet (X ∩ D)}
  have hFnullfin : Fnull.Finite := hFfin.subset (fun X hX => hX.1)
  have hUnull : volume (⋃₀ ((fun X => X ∩ D) '' Fnull)) = 0 := by
    rw [Set.sUnion_image]
    exact (measure_biUnion_null_iff (s := fun X : Set V3 => X ∩ D) (I := Fnull)
      hFnullfin.countable).mpr (fun X hX => hX.2)
  have hsph : volume (Metric.closedBall u0 1 \ Metric.ball u0 1) = 0 := by
    rw [Metric.closedBall_sdiff_ball]
    exact MeasureTheory.Measure.addHaar_sphere volume u0 1
  have hsub : D \ T ⊆ ⋃₀ ((fun X => X ∩ D) '' Fnull) ∪
      (Metric.closedBall u0 1 \ Metric.ball u0 1) := by
    rintro z ⟨hz, hzT⟩
    by_cases hball : z ∈ Metric.ball u0 1
    · obtain ⟨t, ht, hzr⟩ := hrogers ⟨hball, hDconeC hz⟩
      obtain ⟨vl0, hvl0, rfl⟩ := Set.mem_setOf_eq.mp ht
      have hbarvl0 : barV V 3 vl0 := hvl0.1
      have htrvl0 : truncateSimplex 1 vl0 = [u0, u1] := hvl0.2
      obtain ⟨i, hi4, hzi⟩ := SLTSTLO1 V vl0 z hs hp hbarvl0 hzr
      rcases Nat.lt_or_ge i 2 with hlt | hge
      · rcases Nat.eq_zero_or_pos i with rfl | h0pos
        · exfalso
          rw [(MCELL_EXPLICIT 0 V vl0).1, mcell0, p23_hdV_eq_u0 ⟨hbarvl0, htrvl0⟩] at hzi
          have h1s2 : (1:ℝ) < Real.sqrt 2 :=
            (Real.lt_sqrt (by positivity)).mpr (by norm_num : (1:ℝ) ^ 2 < 2)
          exact hzi.2 (Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hball) h1s2))
        · have hi1 : i = 1 := by omega
          subst hi1; exfalso
          rw [(MCELL_EXPLICIT 1 V vl0).2.1, mcell1,
            p23_hdTail_eq_u1 ⟨hbarvl0, htrvl0⟩, p23_hdV_eq_u0 ⟨hbarvl0, htrvl0⟩,
            htrvl0] at hzi
          by_cases hcond : Real.sqrt 2 ≤ hl vl0
          · rw [if_pos hcond] at hzi; exact hzi.2 (hcHl z (hDconeC hz))
          · rw [if_neg hcond] at hzi; simp at hzi
      · by_cases hnull : nullSet (mcell i V vl0 ∩ D)
        · refine Set.mem_union_left _ (Set.mem_sUnion.mpr ⟨mcell i V vl0 ∩ D,
            ⟨mcell i V vl0, ⟨Set.mem_iUnion₂.mpr ⟨i, Set.mem_Iic.mpr hi4,
              ⟨vl0, hvl0, rfl⟩⟩, hnull⟩, rfl⟩, Set.mem_inter hzi hz⟩)
        · exfalso
          have hnullX : ¬ nullSet (mcell i V vl0) := fun h0 =>
            hnull (measure_mono_null Set.inter_subset_left h0)
          have hXE : mcell i V vl0 ∈ grutotiEdgeCells V e := by
            rw [he]
            exact p23_vx_forward_bridge_cell V vl0 i (mcell i V vl0) u0 u1 hs hp
              hbarvl0 hge hi4 rfl hnullX hne htrvl0
          exact hzT (Set.mem_sUnion.mpr ⟨mcell i V vl0 ∩ D,
            ⟨mcell i V vl0, hXE, rfl⟩, Set.mem_inter hzi hz⟩)
    · exact Set.mem_union_right _ (Set.mem_sdiff_of_mem (hDball hz) hball)
  exact measure_mono_null hsub (measure_union_null hUnull hsph)

/-- Pointwise per-cell wedge-volume identity `vol (X ∩ D) = vol D * dihX / (2π)`. -/
private theorem grutoti_pivot_pointwise (V : Set V3) (u0 u1 : V3) (e : Set V3) (r d : ℝ)
    (hr : 0 < r) (hr1 : r ≤ 1) (hd : 0 < d) (hd1 : d < 1) (he : e = {u0, u1})
    (hs : saturated V) (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V)
    (hne : u0 ≠ u1) (hhl : hl [u0, u1] < Real.sqrt 2)
    (hw1 : hl [u0, u1] / Real.sqrt 2 ≤ d)
    (hw3 : ∀ vl : List V3, barV V 3 vl → truncateSimplex 1 vl = [u0, u1] →
      ¬nullSet (mcell 3 V vl ∩ grutotiConicCap u0 u1 r d) →
      (∀ z ∈ (affineSpan ℝ {u1, elV vl 2, mxi V vl} : Set V3), r ≤ dist u0 z) ∧
        ∀ z ∈ convexHull ℝ ({elV vl 2, mxi V vl} : Set V3), z ∉ rconeGt u0 u1 d)
    (hw4 : ∀ vl : List V3, barV V 3 vl → truncateSimplex 1 vl = [u0, u1] →
      ¬nullSet (mcell 4 V vl ∩ grutotiConicCap u0 u1 r d) →
      (∀ z ∈ (affineSpan ℝ {u1, elV vl 2, elV vl 3} : Set V3), r ≤ dist u0 z) ∧
        ∀ z ∈ convexHull ℝ ({elV vl 2, elV vl 3} : Set V3), z ∉ rconeGt u0 u1 d)
    {X : Set V3} (hX : X ∈ grutotiEdgeCells V e) :
    volume.real (X ∩ grutotiConicCap u0 u1 r d) =
      volume.real (grutotiConicCap u0 u1 r d) * dihX V X (u0, u1) / (2 * Real.pi) := by
  by_cases hnullX : nullSet X
  · have hvXY : volume (X ∩ grutotiConicCap u0 u1 r d) = 0 :=
      measure_mono_null Set.inter_subset_left hnullX
    rw [p23_dihX_of_nullSet V X (u0, u1) hnullX]
    rw [Measure.real_def, hvXY, Measure.real_def, mul_zero, zero_div]
    exact ENNReal.toReal_zero
  · obtain ⟨hmv, hed⟩ := hX
    rw [he] at hed
    obtain ⟨p, q, hpq, hpVX, hqVX, _⟩ := Set.mem_setOf_eq.mp hed
    have hu0VX : u0 ∈ VX V X := by
      have h1 : u0 ∈ ({u0, u1} : Set V3) := by simp
      rw [hpq] at h1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      rcases h1 with rfl | rfl <;> assumption
    have hu1VX : u1 ∈ VX V X := by
      have h1 : u1 ∈ ({u0, u1} : Set V3) := by simp
      rw [hpq] at h1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      rcases h1 with rfl | rfl <;> assumption
    by_cases hwit : ∃ w : ℕ × List V3, w.1 ≤ 4 ∧ barV V 3 w.2 ∧
        X = mcell w.1 V w.2 ∧ initialSublist [u0, u1] w.2
    · have hnX := p23_pivot_cell_nn V u0 u1 r d X hr hr1 hd hd1 hne hhl hnullX
        hp hw1 hmv hu0VX hu1VX hwit
      exact p23_pivot_cell_eq V u0 u1 r d X hr hr1 hd hd1 hne hnullX hnX hp
        hw1 hw3 hw4 hwit
    · obtain ⟨j, wl, hXw, hbarw⟩ := Set.mem_setOf_eq.mp hmv
      have hXwit : ∃ w : ℕ × List V3, w.1 ≤ 4 ∧ barV V 3 w.2 ∧
          X = mcell w.1 V w.2 :=
        ⟨(min j 4, wl), by omega, hbarw, by rw [hXw, p23_mcell_reduce]⟩
      have hcp := Classical.epsilon_spec
        (p := fun w : ℕ × List V3 => w.1 ≤ 4 ∧ barV V 3 w.2 ∧
          X = mcell w.1 V w.2) hXwit
      have hkge2 := p23_edge_cell_k_ge_two V X u0 u1 hmv hu0VX hu1VX hne
      rcases Nat.lt_or_ge (cellParams V X).1 3 with hk2 | hk34
      · have hkcp2 : (cellParams V X).1 = 2 := by omega
        have hbarcp : barV V 3 (cellParams V X).2 := hcp.2.1
        have hu0L : u0 ∈ setOfList (truncateSimplex 1 (cellParams V X).2) := by
          unfold VX at hu0VX; simp only [if_neg hnullX] at hu0VX
          rw [if_neg (show (cellParams V X).1 ≠ 0 by omega)] at hu0VX
          rw [show (cellParams V X).1 - 1 = 1 from by omega] at hu0VX; exact hu0VX
        have hu1L : u1 ∈ setOfList (truncateSimplex 1 (cellParams V X).2) := by
          unfold VX at hu1VX; simp only [if_neg hnullX] at hu1VX
          rw [if_neg (show (cellParams V X).1 ≠ 0 by omega)] at hu1VX
          rw [show (cellParams V X).1 - 1 = 1 from by omega] at hu1VX; exact hu1VX
        obtain ⟨w0, w1, w2, w3, hwv⟩ := BARV_3_EXPLICIT V (cellParams V X).2 hbarcp
        have htr1f : truncateSimplex 1 (cellParams V X).2 = [w0, w1] := by
          rw [hwv]; exact (TRUNCATE_SIMPLEX_EXPLICIT_1 w0 w1 w2 w3).2.2
        have hsu : u0 ∈ ({w0, w1} : Set V3) := by
          rw [htr1f] at hu0L; simpa [setOfList] using hu0L
        have hsu1 : u1 ∈ ({w0, w1} : Set V3) := by
          rw [htr1f] at hu1L; simpa [setOfList] using hu1L
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsu hsu1
        rcases hsu with hsu' | hsu'
        · rcases hsu1 with hsu1' | hsu1'
          · exact absurd (hsu1'.trans hsu'.symm).symm hne
          · have htr : truncateSimplex 1 (cellParams V X).2 = [u0, u1] := by
              rw [htr1f, hsu', hsu1']
            obtain ⟨hinit1, -⟩ := p23_trunc_init_len 1 (cellParams V X).2
              (by have h4 := hbarcp.1; omega)
            rw [htr] at hinit1
            have hX2 : X = mcell 2 V (cellParams V X).2 := by
              conv_lhs => rw [hcp.2.2]
              show mcell (cellParams V X).1 V (cellParams V X).2 = mcell 2 V (cellParams V X).2
              rw [hkcp2, (MCELL_EXPLICIT 2 V (cellParams V X).2).2.2.1]
            exact absurd ⟨(2, (cellParams V X).2), by norm_num, hbarcp, hX2, hinit1⟩ hwit
        · rcases hsu1 with hsu1' | hsu1'
          · have hE0 : w0 = elV (cellParams V X).2 0 := by rw [hwv]; simp [elV]
            have hE1 : w1 = elV (cellParams V X).2 1 := by rw [hwv]; simp [elV]
            have hcp2m : mcell2 V (cellParams V X).2 = X := by
              conv_rhs => rw [hcp.2.2]
              show mcell2 V (cellParams V X).2 = mcell (cellParams V X).1 V (cellParams V X).2
              rw [hkcp2, (MCELL_EXPLICIT 2 V (cellParams V X).2).2.2.1]
            obtain ⟨vl, hv01, hv10, -, -, -, hm2eq, hbarv⟩ :=
              MCELL2_PERMUTE_01 V (cellParams V X).2 hs hp hbarcp (by rw [hcp2m]; exact hnullX)
            have hvl0 : elV vl 0 = u0 := hv10.symm.trans (hE1.symm.trans hsu'.symm)
            have hvl1 : elV vl 1 = u1 := hv01.symm.trans (hE0.symm.trans hsu1'.symm)
            have htrv : truncateSimplex 1 vl = [u0, u1] := by
              obtain ⟨v0, v1, v2, v3, hvv⟩ := BARV_3_EXPLICIT V vl hbarv
              have h1 : truncateSimplex 1 vl = [v0, v1] := by
                rw [hvv]; exact (TRUNCATE_SIMPLEX_EXPLICIT_1 v0 v1 v2 v3).2.2
              have hE0v : v0 = elV vl 0 := by rw [hvv]; simp [elV]
              have hE1v : v1 = elV vl 1 := by rw [hvv]; simp [elV]
              rw [h1, hE0v, hE1v, hvl0, hvl1]
            have hX2v : X = mcell 2 V vl := by
              show X = mcell2 V vl; rw [← hm2eq]; exact hcp2m.symm
            exact absurd ⟨(2, vl), by norm_num, hbarv, hX2v,
              (p23_pivot_perm_pack hbarv htrv).1⟩ hwit
          · exact absurd (hsu'.trans hsu1'.symm) hne
      · have hk34' : (cellParams V X).1 = 3 ∨ (cellParams V X).1 = 4 := by
          have h4le : (cellParams V X).1 ≤ 4 := hcp.1; omega
        exact p23_grutoti_pivot_rev_k34 V u0 u1 r d X hs hp hu0 hu1 hr hr1 hd hd1
          hne hhl hw1 hw3 hw4 hmv hu0VX hu1VX hnullX hk34' hwit

/-- **Shared GRUTOTI / REUHADY conic-cap edge-cell volume package**:
for any short edge `{u0, u1}` (`hl [u0, u1] < √2`), produces a conic cap
`D = grutotiConicCap u0 u1 r d` (`0 < r ≤ 1`, `0 < d < 1`) such that the
edge-cell family `s = grutotiEdgeCells V e` is finite, measurable, pairwise
almost disjoint, covers `D` up to a null set, and satisfies the pointwise
dihedral-volume law `vol (X ∩ D) = vol D * dihX V X (u0, u1) / (2π)`. -/
theorem grutoti_edge_cap_package (V : Set V3) (u0 u1 : V3) (e : Set V3)
    (hs : saturated V) (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V)
    (hne : u0 ≠ u1) (hhl : hl [u0, u1] < Real.sqrt 2) (he : e = {u0, u1}) :
    ∃ r d : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < d ∧ d < 1 ∧
      (grutotiEdgeCells V e).Finite ∧
      0 < volume.real (grutotiConicCap u0 u1 r d) ∧
      (∀ X ∈ grutotiEdgeCells V e, MeasurableSet (X ∩ grutotiConicCap u0 u1 r d)) ∧
      (∀ X ∈ grutotiEdgeCells V e, ∀ Y ∈ grutotiEdgeCells V e, X ≠ Y →
        volume ((X ∩ grutotiConicCap u0 u1 r d) ∩
          (Y ∩ grutotiConicCap u0 u1 r d)) = 0) ∧
      (∀ X ∈ grutotiEdgeCells V e, volume (X ∩ grutotiConicCap u0 u1 r d) ≠ ⊤) ∧
      volume (grutotiConicCap u0 u1 r d \
          ⋃₀ ((fun X => X ∩ grutotiConicCap u0 u1 r d) '' grutotiEdgeCells V e)) = 0 ∧
      (∀ X ∈ grutotiEdgeCells V e,
        volume.real (X ∩ grutotiConicCap u0 u1 r d) =
          volume.real (grutotiConicCap u0 u1 r d) * dihX V X (u0, u1) / (2 * Real.pi)) := by
  obtain ⟨c, r, d, _hc0, _hc1, hr0, hr1, hd0, hd1, hcd, _hcover, hhw1, hcWc,
    hcHlc, hhw3, hhw4⟩ := p23_region_data_full V u0 u1 e hs hp hu0 hu1 hne hhl he
  refine ⟨r, d, hr0, hr1, hd0, hd1,
    FINITE_EDGE_X2 V e u0 u1 hp hs he,
    volumeConicCapPos hr0 hd0 hd1 hne,
    p23_grutoti_edge_cap_measurable V u0 u1 e r d hs hp,
    p23_grutoti_edge_pairwise_null V u0 u1 e r d hs hp,
    p23_grutoti_edge_vol_ne_top V u0 u1 e r d hr1,
    p23_grutoti_cap_sdiff_null V u0 u1 e r d hs hp hu0 hu1 hne hhl he hr1 ⟨c, hcd, hcWc, hcHlc⟩,
    fun X hX => grutoti_pivot_pointwise V u0 u1 e r d hr0 hr1 hd0 hd1 he hs hp hu0 hu1 hne
      hhl hhw1 hhw3 hhw4 hX⟩

/-! ## Capstone -/

/-- HOL `GRUTOTI` (GRUTOTI.hl:60-8001): the dihedral angles of all Marchal
cells along a short edge sum to `2π`. -/
theorem GRUTOTI : ∀ (V : Set V3) (u0 u1 : V3) (e : Set V3), saturated V →
    Packing V → u0 ∈ V → u1 ∈ V → u0 ≠ u1 → hl [u0, u1] < Real.sqrt 2 →
    e = {u0, u1} →
    setSum {X | X ∈ mcellSet V ∧ e ∈ edgeX V X} (fun t => dihX V t (u0, u1)) =
      2 * Real.pi := by
  intro V u0 u1 e hs hp hu0 hu1 hne hhl he
  obtain ⟨r, d, _hr0, hr1, _hd0, _hd1, hfin, hvol, hmeas, hpair, htop, hcovNull, hpt⟩ :=
    grutoti_edge_cap_package V u0 u1 e hs hp hu0 hu1 hne hhl he
  set D := grutotiConicCap u0 u1 r d
  set T := ⋃₀ ((fun X => X ∩ D) '' grutotiEdgeCells V e)
  have hTD : T ⊆ D := by
    rintro z hz; obtain ⟨_, ⟨_, _, rfl⟩, hzY⟩ := Set.mem_sUnion.mp hz; exact hzY.2
  have hDtop : volume D ≠ ⊤ := ne_of_lt (lt_of_le_of_lt
    (measure_mono fun z hz => Metric.closedBall_subset_closedBall hr1
      (grutoti_cap_subset_closedBall u0 u1 r d hz)) measure_closedBall_lt_top)
  have hTtop : volume T ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono hTD) (lt_top_iff_ne_top.mpr hDtop))
  have hcov : volume.real T = volume.real D := by
    have hDT : volume D ≤ volume T := by
      have h1 : D ⊆ T ∪ (D \ T) := fun z hz => by
        by_cases h : z ∈ T; exact Or.inl h; exact Or.inr ⟨hz, h⟩
      calc volume D ≤ volume (T ∪ (D \ T)) := measure_mono h1
        _ ≤ volume T + volume (D \ T) := measure_union_le _ _
        _ = volume T := by rw [hcovNull, add_zero]
    exact le_antisymm ((ENNReal.toReal_le_toReal hTtop hDtop).mpr (measure_mono hTD))
      ((ENNReal.toReal_le_toReal hDtop hTtop).mpr hDT)
  have hsum : setSum (grutotiEdgeCells V e) (fun X => volume.real (X ∩ D)) = volume.real D := by
    rw [p23_measure_setSum_biUnion hfin hmeas hpair htop]; exact hcov
  have hpivot : setSum (grutotiEdgeCells V e) (fun X => volume.real (X ∩ D)) =
      setSum (grutotiEdgeCells V e) (fun X => volume.real D * dihX V X (u0, u1) / (2 * Real.pi)) :=
    p23_setSum_congr hfin fun X hX => hpt X hX
  have hlin := grutoti_setSum_mul_div (grutotiEdgeCells V e)
    (volume.real D) (fun X => dihX V X (u0, u1)) hfin
  exact grutoti_concl_arith _ _ _ hvol hsum (hpivot.trans hlin)

end Kepler.Text
