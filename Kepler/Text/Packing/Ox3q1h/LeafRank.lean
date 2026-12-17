/-
Kepler.Text.Packing.Ox3q1h.LeafRank — Modular `OXLZLEZ` / 3q1h cell-cluster layer.
-/
module

public import Kepler.Text.Packing.Ox3q1h.Defs

@[expose] public section

/-!
# Leaf Ranking Around a Spine Edge (`Kepler.Text.Packing.Ox3q1h.LeafRank`)

Establishes finiteness, boundedness, symmetry, and azimuth-ordered periodic
enumeration (`LEAF_RANKING_LEMMA`) of the leaf set `s_leaf V [u0, u1]` around a
packing spine edge, together with wedge containment (`MCELL_IN_WEDGE`), cell
avoidance (`MCELL_AVOID_LEAVES`), and the `LEAF_RANK_GG_SUM` cluster sum identity
for Flyspeck `OXLZLEZ`.
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Pointwise

theorem LEAF_RANKING_LEMMA (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ)
    (hn : 0 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V ul) n) (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) :
    ∃ f : ℕ → V3, f '' (univ : Set ℕ) = s_leaf V ul ∧
      (∀ i, f (i + n) = f i) ∧
      (∀ i j, i < n → j < n → i < j →
        azim (elV ul 0) (elV ul 1) w0 (f i) < azim (elV ul 0) (elV ul 1) w0 (f j)) := by
  classical
  obtain ⟨g, himg, hmono⟩ := STRICT_SORT_FINITE (α := V3)
    (lt := fun v w => azim (elV ul 0) (elV ul 1) w0 v ≤ azim (elV ul 0) (elV ul 1) w0 w)
    (s_leaf V ul) n
    (fun x y hx hy h1 h2 =>
      p25_leaf_azim_inj V ul w0 x y hp hs hnc hx hy (le_antisymm h1 h2))
    (fun _ _ _ _ _ _ h1 h2 => le_trans h1 h2)
    hsize
  refine ⟨fun i => g (i % n + 1), ?_, ?_, ?_⟩
  · ext q
    constructor
    · rintro ⟨i, -, rfl⟩
      have h1 : i % n + 1 ∈ Set.Icc 1 n :=
        ⟨by omega, by have := Nat.mod_lt i hn; omega⟩
      have hmem : g (i % n + 1) ∈ g '' Set.Icc 1 n := ⟨i % n + 1, h1, rfl⟩
      rw [himg]
      exact hmem
    · intro hq
      rw [himg] at hq
      obtain ⟨k, hk, rfl⟩ := hq
      obtain ⟨hk1, hk2⟩ := Set.mem_Icc.mp hk
      refine ⟨k - 1, Set.mem_univ _, ?_⟩
      have hklt : k - 1 < n := by omega
      show g ((k - 1) % n + 1) = g k
      rw [show ((k - 1 : ℕ) % n) = k - 1 from Nat.mod_eq_of_lt hklt,
        show k - 1 + 1 = k from by omega]
  · intro i
    have hmod : (i + n) % n = i % n := Nat.add_mod_right i n
    show g ((i + n) % n + 1) = g (i % n + 1)
    rw [hmod]
  · intro i j hi hj hij
    have hmi : i % n = i := Nat.mod_eq_of_lt hi
    have hmj : j % n = j := Nat.mod_eq_of_lt hj
    have hm1 : i + 1 ∈ Set.Icc 1 n := ⟨by omega, by omega⟩
    have hm2 : j + 1 ∈ Set.Icc 1 n := ⟨by omega, by omega⟩
    have hle := hmono (i + 1) (j + 1) hm1 hm2 (by omega)
    show azim (elV ul 0) (elV ul 1) w0 (g (i % n + 1)) <
      azim (elV ul 0) (elV ul 1) w0 (g (j % n + 1))
    rw [hmi, hmj]
    exact not_le.mp hle

theorem S_LEAF_SET (V : Set V3) (ul : List V3) :
    s_leaf V ul = {u | leaf V [elV ul 0, elV ul 1, u] ∧
      (ccKe V [elV ul 0, elV ul 1, u] = 4 ∨ ccKe V [elV ul 1, elV ul 0, u] = 4)} :=
  rfl

theorem LEAF_RANK_COLLINEAR (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (k : ℕ) (hp : Packing V) (hs : saturated V) (hr : leaf_rank V ul w0 n f) :
    ¬ Collinear3 (elV ul 0) (elV ul 1) (f k) := by
  have hm : f k ∈ s_leaf V ul := by
    have h1 : f k ∈ f '' (univ : Set ℕ) := ⟨k, Set.mem_univ _, rfl⟩
    exact hr.1 ▸ h1
  exact s_leaf_collinear V ul (f k) hp hs hm

theorem S_LEAF_SUBSET_PACKING (V : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) : s_leaf V ul ⊆ V := by
  intro x hx
  have hleaf : barV V 2 [elV ul 0, elV ul 1, x] := hx.1.1
  obtain ⟨-, hpre⟩ := hleaf
  have hv := hpre [elV ul 0, elV ul 1, x] ⟨⟨[], rfl⟩, by simp⟩
  exact hv.2.1 (by simp [setOfList])

theorem p25_not_affdep3 {a b x : V3} (hab : a ≠ b) (hax : a ≠ x) (_hbx : b ≠ x)
    (hcol : ¬ Collinear3 a b x) : ¬ affineDependent ({a, b, x} : Set V3) := by
  intro haff
  have hmem_a : (a : V3) ∈ ({a, b, x} : Set V3) := by simp
  refine haff ((affineIndependent_set_iff_linearIndependent_vsub (k := ℝ) hmem_a).mpr ?_)
  have hdiff : (({a, b, x} : Set V3) \ {a}) = ({b, x} : Set V3) := by
    ext z
    by_cases hz : z = a
    · subst hz; simp [hab, hax]
    · simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, hz,
        not_false_iff]
      by_cases h1 : z = b <;> by_cases h2 : z = x <;> simp [h1, h2]
  have himg : ((fun p : V3 => (p -ᵥ a)) '' ({b, x} : Set V3))
      = ({b - a, x - a} : Set V3) := by
    rw [Set.image_insert_eq, Set.image_singleton]
    rfl
  rw [hdiff, himg]
  apply (linearIndependent_subtype_iff).mpr
  refine LinearIndepOn.id_insert (s := ({x - a} : Set V3)) ?_ ?_
  · exact LinearIndepOn.singleton (show (x - a : V3) ≠ 0 from sub_ne_zero.mpr hax.symm)
  · intro hm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    by_cases hc0 : c = 0
    · rw [hc0, zero_smul] at hc
      exact hab (sub_eq_zero.mp hc.symm).symm
    · exact hcol ((collinear3_iff_smul (hw := Ne.symm hab)).mpr ⟨c⁻¹, by
        rw [hc.symm, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩)

theorem S_LEAF_BOUNDED (V : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) :
    s_leaf V ul ⊆ Metric.ball (elV ul 0) (2 * Real.sqrt 2) := by
  intro x hx
  have hleaf : leaf V [elV ul 0, elV ul 1, x] := hx.1
  have hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) x := s_leaf_collinear V ul x hp hs hx
  have h01 : (elV ul 0 : V3) ≠ elV ul 1 := by
    intro he
    refine hnc (show Collinear ℝ ({elV ul 0, elV ul 1, x} : Set V3) from ?_)
    have hset : ({elV ul 0, elV ul 1, x} : Set V3) = ({elV ul 1, x} : Set V3) := by
      rw [he]; ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]; exact collinear_pair _ _ _
  have h0x : (elV ul 0 : V3) ≠ x := by
    intro he
    refine hnc (show Collinear ℝ ({elV ul 0, elV ul 1, x} : Set V3) from ?_)
    have hset : ({elV ul 0, elV ul 1, x} : Set V3) = ({x, elV ul 1} : Set V3) := by
      rw [he]; ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]; exact collinear_pair _ _ _
  have h1x : (elV ul 1 : V3) ≠ x := by
    intro he
    refine hnc (show Collinear ℝ ({elV ul 0, elV ul 1, x} : Set V3) from ?_)
    have hset : ({elV ul 0, elV ul 1, x} : Set V3) = ({elV ul 0, x} : Set V3) := by
      rw [he]; ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]; exact collinear_pair _ _ _
  have haff : ¬ affineDependent ({elV ul 0, elV ul 1, x} : Set V3) :=
    p25_not_affdep3 h01 h0x h1x hnc
  have hradlt : radV ({elV ul 0, elV ul 1, x} : Set V3) < Real.sqrt 2 := by
    have h2 : hl [elV ul 0, elV ul 1, x] < Real.sqrt 2 := hleaf.2
    rw [hl] at h2
    have hset : setOfList [elV ul 0, elV ul 1, x] = ({elV ul 0, elV ul 1, x} : Set V3) := by
      ext q; simp [setOfList]
    rw [hset] at h2
    exact h2
  have d0 := OAPVION2_concl ({elV ul 0, elV ul 1, x} : Set V3) haff (elV ul 0) (by simp)
  have d1 := OAPVION2_concl ({elV ul 0, elV ul 1, x} : Set V3) haff x (by simp)
  have htri : dist (elV ul 0) x ≤
      dist (elV ul 0) (circumcenter ({elV ul 0, elV ul 1, x} : Set V3)) +
        dist (circumcenter ({elV ul 0, elV ul 1, x} : Set V3)) x :=
    dist_triangle _ _ _
  rw [dist_comm (elV ul 0) (circumcenter ({elV ul 0, elV ul 1, x} : Set V3)), ← d0, ← d1] at htri
  simp only [Metric.mem_ball]
  rw [dist_comm x (elV ul 0)]
  linarith

theorem S_LEAF_FINITE (V : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) : (s_leaf V ul).Finite := by
  have hb := S_LEAF_BOUNDED V ul hp hs
  have hsub := S_LEAF_SUBSET_PACKING V ul hp hs
  refine Set.Finite.subset
    (hp.finite_inter_ball (2 * Real.sqrt 2 + ‖(elV ul 0 : V3)‖ + 1)) ?_
  intro x hx
  have hbc := hb hx
  refine ⟨hsub hx, ?_⟩
  have hdist : ‖(x : V3)‖ ≤ ‖(x - elV ul 0 : V3)‖ + ‖(elV ul 0 : V3)‖ := by
    conv_lhs => rw [show (x : V3) = (x - elV ul 0) + elV ul 0 from by abel]
    exact norm_add_le _ _
  simp only [Metric.mem_ball] at hbc
  rw [dist_eq_norm] at hbc
  simp only [Metric.mem_ball, dist_zero_right]
  linarith

private theorem p25_take_cancel {α : Type*} {l1 l2 : List α} (n : ℕ) (h : n ≤ l1.length) :
    (l1 ++ l2).take n = l1.take n := by
  induction l1 generalizing n with
  | nil => simp at h; simp [h]
  | cons a t ih =>
    cases n with
    | zero => simp
    | succ n =>
      have key : (t ++ l2).take n = t.take n := ih n (Nat.le_of_succ_le_succ h)
      simp [key]

private theorem p25_leaf_swap (V : Set V3) (hp : Packing V) (a b c : V3)
    (hle : leaf V [a, b, c]) : leaf V [b, a, c] := by
  have hlt : hl [a, b, c] < Real.sqrt 2 := hle.2
  have horig := hle.1.2
  have h2 := horig [a, b] ⟨⟨[c], rfl⟩, by simp⟩
  have h3 := horig [a, b, c] ⟨⟨[], rfl⟩, by simp⟩
  have hvb : voronoiList V [b] = voronoiClosed V b := by
    refine Set.ext fun q => ?_
    simp only [voronoiList, voronoiSet, Set.mem_sInter]
    constructor
    · intro h
      exact h (voronoiClosed V b) ⟨b, by simp [setOfList], rfl⟩
    · intro h t ht
      obtain ⟨v, hv, hvt⟩ := ht
      subst hvt
      rw [show v = b from by simpa [setOfList] using hv]
      exact h
  have hsetabc : setOfList [b, a, c] = setOfList [a, b, c] := by
    refine Set.ext fun q => ?_
    simp only [setOfList, Set.mem_setOf_eq]
    constructor
    · intro h
      rcases List.mem_cons.mp h with h1 | h
      · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl h1)))
      rcases List.mem_cons.mp h with h1 | h
      · exact List.mem_cons.mpr (Or.inl h1)
      · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr h)))
    · intro h
      rcases List.mem_cons.mp h with h1 | h
      · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl h1)))
      rcases List.mem_cons.mp h with h1 | h
      · exact List.mem_cons.mpr (Or.inl h1)
      · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr h)))
  have hsetab : setOfList [b, a] = setOfList [a, b] := by
    refine Set.ext fun q => ?_
    simp only [setOfList, Set.mem_setOf_eq]
    constructor
    · intro h
      rcases List.mem_cons.mp h with h1 | h
      · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl h1)))
      rcases List.mem_cons.mp h with h1 | h
      · exact List.mem_cons.mpr (Or.inl h1)
      · exact absurd h (by simp)
    · intro h
      rcases List.mem_cons.mp h with h1 | h
      · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl h1)))
      rcases List.mem_cons.mp h with h1 | h
      · exact List.mem_cons.mpr (Or.inl h1)
      · exact absurd h (by simp)
  refine ⟨⟨by rfl, ?_⟩, ?_⟩
  · intro vl hv
    obtain ⟨zl, hzl⟩ := hv.1
    have htake : vl = [b, a, c].take vl.length := by
      rw [hzl, p25_take_cancel vl.length (Nat.le_refl _), List.take_length]
    rcases zl with _ | ⟨y, t⟩
    · have hv0 : vl = [b, a, c] := by
        rw [List.append_nil] at hzl
        exact hzl.symm
      subst hv0
      refine ⟨h3.1, ?_, ?_⟩
      · rw [hsetabc]; exact h3.2.1
      · have he : voronoiList V [b, a, c] = voronoiList V [a, b, c] := by
          show voronoiSet V (setOfList [b, a, c]) = voronoiSet V (setOfList [a, b, c])
          rw [hsetabc]
        rw [he]
        exact h3.2.2
    · rcases t with _ | u
      · have hv2 : vl.length = 2 := by
          have h := congrArg List.length hzl
          simp only [List.length_append, List.length_cons, List.length_nil] at h
          omega
        have hveq : vl = [b, a] := by
          rw [hv2] at htake
          simpa using htake
        subst hveq
        refine ⟨h2.1, ?_, ?_⟩
        · rw [hsetab]; exact h2.2.1
        · have he : voronoiList V [b, a] = voronoiList V [a, b] := by
            show voronoiSet V (setOfList [b, a]) = voronoiSet V (setOfList [a, b])
            rw [hsetab]
          rw [he]
          exact h2.2.2
      · have hv1 : vl.length = 1 := by
          have h := congrArg List.length hzl
          simp only [List.length_append, List.length_cons, List.length_nil] at h
          omega
        have hveq : vl = [b] := by
          rw [hv1] at htake
          simpa using htake
        subst hveq
        refine ⟨by simp, ?_, ?_⟩
        · intro q hq
          have hqb : q = b := by simpa [setOfList] using hq
          refine h3.2.1 ?_
          simp only [setOfList, List.mem_cons]
          exact Or.inr (Or.inl hqb)
        · rw [hvb, AFF_DIM_VORONOI_CLOSED V b hp]
          simp
  · show radV (setOfList [b, a, c]) < Real.sqrt 2
    rwa [hsetabc]

theorem S_LEAF_SYM (V : Set V3) (u0 u1 : V3) (hp : Packing V) (hs : saturated V) :
    s_leaf V [u1, u0] = s_leaf V [u0, u1] := by
  have h0 : elV [u1, u0] 0 = u1 := rfl
  have h1 : elV [u1, u0] 1 = u0 := rfl
  have h2 : elV [u0, u1] 0 = u0 := rfl
  have h3 : elV [u0, u1] 1 = u1 := rfl
  ext u
  show (leaf V [elV [u1, u0] 0, elV [u1, u0] 1, u] ∧
      (ccKe V [elV [u1, u0] 0, elV [u1, u0] 1, u] = 4 ∨
        ccKe V [elV [u1, u0] 1, elV [u1, u0] 0, u] = 4)) ↔
    (leaf V [elV [u0, u1] 0, elV [u0, u1] 1, u] ∧
      (ccKe V [elV [u0, u1] 0, elV [u0, u1] 1, u] = 4 ∨
        ccKe V [elV [u0, u1] 1, elV [u0, u1] 0, u] = 4))
  rw [h0, h1, h2, h3]
  constructor
  · rintro ⟨h, hc⟩
    refine ⟨p25_leaf_swap V hp u1 u0 u h, ?_⟩
    rcases hc with hc | hc
    · exact Or.inr hc
    · exact Or.inl hc
  · rintro ⟨h, hc⟩
    refine ⟨p25_leaf_swap V hp u0 u1 u h, ?_⟩
    rcases hc with hc | hc
    · exact Or.inr hc
    · exact Or.inl hc

theorem MCELL_AVOID_LEAVES (V : Set V3) (ul : List V3) (X : Set V3) (hp : Packing V)
    (hs : saturated V) (hn : ¬ nullSet X) (hm : X ∈ mcellSet V) :
    ∃ v, v ∈ X ∧ ∀ u, u ∈ s_leaf V ul → ¬ v ∈ affGe {elV ul 0, elV ul 1} {u} := by
  by_contra hcon
  push_neg at hcon
  have hsub : X ⊆ ⋃ u ∈ (s_leaf V ul), affGe {elV ul 0, elV ul 1} {u} := by
    intro v hv
    obtain ⟨u, hu, hvu⟩ := hcon v hv
    exact Set.mem_biUnion hu hvu
  have hsfin := S_LEAF_FINITE V ul hp hs
  have hnull : volume (⋃ u ∈ (s_leaf V ul), affGe {elV ul 0, elV ul 1} {u}) = 0 :=
    (measure_biUnion_null_iff hsfin.countable).mpr
      (fun u _ => NULLSET_AFF_2_1 (elV ul 0) (elV ul 1) u)
  exact hn (measure_mono_null hsub hnull)

private theorem p25w3_y_ne_x {x y z : V3} (h : ¬ Collinear3 x y z) : y ≠ x := by
  intro hxy
  exact h (by rw [hxy]; exact collinear3_of_eq rfl)

private theorem p25w3_wedge_bounds {x y z p u u' : V3} (hxy : y ≠ x)
    (hz : ¬ Collinear3 x y z) (hp : ¬ Collinear3 x y p) (hu : ¬ Collinear3 x y u)
    (hu' : ¬ Collinear3 x y u')
    (hpw : p ∈ wedge x y u u') (hord : azim x y z u ≤ azim x y z u') :
    azim x y z u < azim x y z p ∧ azim x y z p < azim x y z u' := by
  have hdec : azim x y z u' = azim x y z u + azim x y u u' :=
    sum4_azim_fan hxy hz hu hu' hord
  rw [wedge, Set.mem_setOf_eq] at hpw
  obtain ⟨-, hpa, hpb⟩ := hpw
  rcases le_total (azim x y z u) (azim x y z p) with hc | hc
  · have hcp : azim x y z p = azim x y z u + azim x y u p :=
      sum4_azim_fan hxy hz hu hp hc
    exact ⟨by linarith, by linarith⟩
  · exfalso
    have hcp : azim x y z u = azim x y z p + azim x y p u :=
      sum4_azim_fan hxy hz hp hu hc
    have hcu : azim x y p u ≠ 0 := by
      intro h0
      have h := azim_compl hp hu
      rw [if_pos h0] at h
      linarith
    have hcomp : azim x y u p = 2 * Real.pi - azim x y p u := by
      have h := azim_compl hp hu
      rwa [if_neg hcu] at h
    have hlt := azim_lt_two_pi x y z u'
    have hnn := azim_nonneg x y z p
    linarith

private theorem p25w3_wedge_disjoint_aux (x y z : V3) (n : ℕ) (g : ℕ → V3)
    (h1 : ¬ Collinear3 x y z)
    (h2 : ∀ i : ℕ, i ∈ Finset.Icc 1 n → ¬ Collinear3 x y (g i))
    (h3 : g (n + 1) = g 1)
    (h4 : ∀ j k : ℕ, j ∈ Finset.Icc 1 n → k ∈ Finset.Icc 1 n → j < k →
      azim x y z (g j) < azim x y z (g k))
    {j k : ℕ} (hjk : j < k) (hjn : j ∈ Finset.Icc 1 n) (hkn : k ∈ Finset.Icc 1 n) :
    (wedge x y (g j) (g (j + 1)) ∩ wedge x y (g k) (g (k + 1))) = ∅ := by
  have hxy : y ≠ x := p25w3_y_ne_x h1
  have hn1 : 1 ≤ n := by
    have hk := Finset.mem_Icc.mp hkn
    omega
  have hjn' := Finset.mem_Icc.mp hjn
  have hkn' := Finset.mem_Icc.mp hkn
  have h1I : (1 : ℕ) ∈ Finset.Icc 1 n := by
    refine Finset.mem_Icc.mpr ?_
    omega
  have hnI : n ∈ Finset.Icc 1 n := by
    refine Finset.mem_Icc.mpr ?_
    omega
  have hmem_j1 : (j + 1 : ℕ) ∈ Finset.Icc 1 n := by
    refine Finset.mem_Icc.mpr ?_
    omega
  have hgj1 : ¬ Collinear3 x y (g (j + 1)) := h2 (j + 1) hmem_j1
  have hgk1 : ¬ Collinear3 x y (g (k + 1)) := by
    rcases Nat.lt_or_ge k n with hk | hk
    · have hmem : (k + 1 : ℕ) ∈ Finset.Icc 1 n := by
        refine Finset.mem_Icc.mpr ?_
        omega
      exact h2 (k + 1) hmem
    · have hkeq : k = n := by omega
      rw [hkeq, h3]
      exact h2 1 h1I
  have hordj : azim x y z (g j) ≤ azim x y z (g (j + 1)) :=
    le_of_lt (h4 j (j + 1) hjn hmem_j1 (by omega))
  have hA1j : azim x y z (g 1) ≤ azim x y z (g j) := by
    rcases lt_trichotomy 1 j with h | h | h
    · exact le_of_lt (h4 1 j h1I hjn h)
    · rw [h]
    · omega
  have hAn : azim x y z (g 1) < azim x y z (g n) := h4 1 n h1I hnI (by omega)
  have hstepAn : azim x y z (g n) = azim x y z (g 1) + azim x y (g 1) (g n) :=
    sum4_azim_fan hxy h1 (h2 1 h1I) (h2 n hnI) hAn.le
  have hgn : azim x y (g 1) (g n) ≠ 0 := by
    have hnn := azim_nonneg x y (g 1) (g n)
    intro h0; rw [h0] at hstepAn; linarith
  have hcomp1 : azim x y (g n) (g 1)
      = 2 * Real.pi - (azim x y z (g n) - azim x y z (g 1)) := by
    have h := azim_compl (h2 1 h1I) (h2 n hnI)
    rw [if_neg hgn] at h
    linarith
  rw [Set.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨hp1, hp2⟩ := hp
  have hpnc1 : ¬ Collinear3 x y p := hp1.1
  rcases Nat.lt_or_ge k n with hklt | hkeq
  ·
    have hmem_k1 : (k + 1 : ℕ) ∈ Finset.Icc 1 n := by
      refine Finset.mem_Icc.mpr ?_
      omega
    have hordk : azim x y z (g k) ≤ azim x y z (g (k + 1)) :=
      le_of_lt (h4 k (k + 1) hkn hmem_k1 (by omega))
    have hb1 := p25w3_wedge_bounds hxy h1 hpnc1 (h2 j hjn) hgj1 hp1 hordj
    have hb2 := p25w3_wedge_bounds hxy h1 hpnc1 (h2 k hkn) hgk1 hp2 hordk
    obtain ⟨hb11, hb12⟩ := hb1
    obtain ⟨hb21, hb22⟩ := hb2
    have hmid : azim x y z (g (j + 1)) ≤ azim x y z (g k) := by
      rcases lt_trichotomy (j + 1) k with hlt' | heq' | hgt'
      · exact le_of_lt (h4 (j + 1) k hmem_j1 hkn hlt')
      · rw [heq']
      · exact absurd hgt' (by omega)
    exfalso
    linarith
  ·
    have hkeq : k = n := by omega
    rw [hkeq, h3] at hp2
    rw [wedge, Set.mem_setOf_eq] at hp2
    obtain ⟨-, hlow2, hhigh2⟩ := hp2
    have hb1 := p25w3_wedge_bounds hxy h1 hpnc1 (h2 j hjn) hgj1 hp1 hordj
    obtain ⟨hb11, hb12⟩ := hb1
    have hmid : azim x y z (g (j + 1)) ≤ azim x y z (g n) := by
      rcases lt_trichotomy (j + 1) n with h | h | h
      · exact le_of_lt (h4 (j + 1) n hmem_j1 hnI h)
      · rw [h]
      · exact absurd h (by omega)
    rcases lt_trichotomy (azim x y z (g n)) (azim x y z p) with hcase | hcase | hcase
    · exfalso
      linarith
    · have hstepP : azim x y z (g n) = azim x y z p + azim x y p (g n) :=
        sum4_azim_fan hxy h1 hpnc1 (h2 n hnI) (le_of_eq hcase.symm)
      have hcomp2 : azim x y (g n) p = 0 := by
        have h := azim_compl hpnc1 (h2 n hnI)
        rw [if_pos (by linarith : azim x y p (g n) = 0)] at h
        exact h
      exfalso
      linarith
    · have hstepP : azim x y z (g n) = azim x y z p + azim x y p (g n) :=
        sum4_azim_fan hxy h1 hpnc1 (h2 n hnI) (le_of_lt hcase)
      have hzpos : 0 < azim x y p (g n) := by linarith
      have hcomp2 : azim x y (g n) p = 2 * Real.pi - azim x y p (g n) := by
        have h := azim_compl hpnc1 (h2 n hnI)
        rwa [if_neg (ne_of_gt hzpos)] at h
      exfalso
      linarith

private theorem p25w3_wedge_order_disjoint (x y z : V3) (n : ℕ) (g : ℕ → V3)
    (h1 : ¬ Collinear3 x y z)
    (h2 : ∀ i : ℕ, i ∈ Finset.Icc 1 n → ¬ Collinear3 x y (g i))
    (h3 : g (n + 1) = g 1)
    (h4 : ∀ j k : ℕ, j ∈ Finset.Icc 1 n → k ∈ Finset.Icc 1 n → j < k →
      azim x y z (g j) < azim x y z (g k)) :
    ∀ j k : ℕ, j ∈ Finset.Icc 1 n → k ∈ Finset.Icc 1 n → j ≠ k →
      (wedge x y (g j) (g (j + 1)) ∩ wedge x y (g k) (g (k + 1))) = ∅ := by
  intro j k hj hk hjk
  rcases lt_trichotomy j k with hlt | heq | hgt
  · exact p25w3_wedge_disjoint_aux x y z n g h1 h2 h3 h4 hlt hj hk
  · exact absurd heq hjk
  · rw [Set.inter_comm]
    exact p25w3_wedge_disjoint_aux x y z n g h1 h2 h3 h4 hgt hk hj

private theorem p25w3_wedge_disjoint_leaves (V : Set V3) (ul : List V3) (w0 : V3)
    (n : ℕ) (f : ℕ → V3)
    (hp : Packing V) (hs : saturated V)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0)
    (hr : leaf_rank V ul w0 n f) :
    ∀ i j, i < n → j < n → i ≠ j →
      (wedge (elV ul 0) (elV ul 1) (f i) (f (i + 1)) ∩
        wedge (elV ul 0) (elV ul 1) (f j) (f (j + 1))) = ∅ := by
  set g : ℕ → V3 := fun k => f (k - 1) with hgdef
  have h2 : ∀ i : ℕ, i ∈ Finset.Icc 1 n → ¬ Collinear3 (elV ul 0) (elV ul 1) (g i) := by
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    have hlt : i - 1 < n := by omega
    simpa [g] using LEAF_RANK_COLLINEAR V ul w0 n f (i - 1) hp hs hr
  have h3 : g (n + 1) = g 1 := by
    simp only [g]
    have hper := hr.2.1 0
    simpa using hper
  have h4 : ∀ j k : ℕ, j ∈ Finset.Icc 1 n → k ∈ Finset.Icc 1 n → j < k →
      azim (elV ul 0) (elV ul 1) w0 (g j) < azim (elV ul 0) (elV ul 1) w0 (g k) := by
    intro j k hj hk hjk
    have hj' := Finset.mem_Icc.mp hj
    have hk' := Finset.mem_Icc.mp hk
    have hjm : j - 1 < n := by omega
    have hkm : k - 1 < n := by omega
    have hlt : j - 1 < k - 1 := by omega
    simpa [g] using hr.2.2 (j - 1) (k - 1) hjm hkm hlt
  intro i j hi hj hij
  have hidis := p25w3_wedge_order_disjoint (elV ul 0) (elV ul 1) w0 n g hnc h2 h3 h4
    (i + 1) (j + 1) (by refine Finset.mem_Icc.mpr ?_; omega)
    (by refine Finset.mem_Icc.mpr ?_; omega) (by omega)
  simpa [g] using hidis

theorem MCELL_WEDGE_UNIQUE (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (X : Set V3) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V ul) n)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0)
    (hr : leaf_rank V ul w0 n f) (hm : X ∈ mcellSet V) (hn : ¬ nullSet X)
    (he : {elV ul 0, elV ul 1} ∈ edgeX V X) :
    ∀ i j, i < n → j < n →
      X ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)) →
      X ⊆ wedgeGe (elV ul 0) (elV ul 1) (f j) (f (j + 1)) → i = j := by
  classical
  have _ := hm
  have _ := he
  have _ := hsize
  have hcol : ∀ k, ¬ Collinear3 (elV ul 0) (elV ul 1) (f k) := fun k =>
    LEAF_RANK_COLLINEAR V ul w0 n f k hp hs hr
  intro i j hi hj hWi hWj
  by_contra hne
  by_cases hn1 : n ≤ 1
  · omega
  have hdis := p25w3_wedge_disjoint_leaves V ul w0 n f hp hs hnc hr i j hi hj hne
  have hsub : X ⊆ affGe ({elV ul 0, elV ul 1} : Set V3) ({f i} : Set V3) ∪
      affGe ({elV ul 0, elV ul 1} : Set V3) ({f (i + 1)} : Set V3) ∪
      affGe ({elV ul 0, elV ul 1} : Set V3) ({f j} : Set V3) ∪
      affGe ({elV ul 0, elV ul 1} : Set V3) ({f (j + 1)} : Set V3) := by
    intro z hz
    have h1 := WEDGE_WEDGE_GE (elV ul 0) (elV ul 1) (f i) (f (i + 1)) (hcol i)
      (hcol (i + 1)) (hWi hz)
    have h2 := WEDGE_WEDGE_GE (elV ul 0) (elV ul 1) (f j) (f (j + 1)) (hcol j)
      (hcol (j + 1)) (hWj hz)
    rcases h1 with (hw1 | hA) | hB
    · rcases h2 with (hw2 | hAj) | hBj
      · have hmem : z ∈ (wedge (elV ul 0) (elV ul 1) (f i) (f (i + 1)) ∩
            wedge (elV ul 0) (elV ul 1) (f j) (f (j + 1))) := ⟨hw1, hw2⟩
        rw [hdis] at hmem
        exact absurd hmem (Set.notMem_empty z)
      · exact Or.inl (Or.inr hAj)
      · exact Or.inr hBj
    · exact Or.inl (Or.inl (Or.inl hA))
    · exact Or.inl (Or.inl (Or.inr hB))
  have hnull : volume (affGe ({elV ul 0, elV ul 1} : Set V3) ({f i} : Set V3) ∪
      affGe ({elV ul 0, elV ul 1} : Set V3) ({f (i + 1)} : Set V3) ∪
      affGe ({elV ul 0, elV ul 1} : Set V3) ({f j} : Set V3) ∪
      affGe ({elV ul 0, elV ul 1} : Set V3) ({f (j + 1)} : Set V3)) = 0 := by
    refine measure_union_null (measure_union_null (measure_union_null ?_ ?_) ?_) ?_
    · exact NULLSET_AFF_2_1 _ _ _
    · exact NULLSET_AFF_2_1 _ _ _
    · exact NULLSET_AFF_2_1 _ _ _
    · exact NULLSET_AFF_2_1 _ _ _
  exact hn (measure_mono_null hsub hnull)

theorem LEAF_RANK_PERIODIC (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hr : leaf_rank V ul w0 n f) : periodic f n := hr.2.1

theorem LEAF_RANK_AZIM_INJ (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i j : ℕ) (hs : saturated V) (hp : Packing V) (hn : n ≠ 0)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hr : leaf_rank V ul w0 n f) :
    (azim (elV ul 0) (elV ul 1) (f i) (f j) = 0 ↔ i % n = j % n) := by
  have hper : periodic f n := LEAF_RANK_PERIODIC V ul w0 n f hr
  have hcol : ∀ k : ℕ, ¬ Collinear3 (elV ul 0) (elV ul 1) (f k) := fun k =>
    LEAF_RANK_COLLINEAR V ul w0 n f k hp hs hr
  constructor
  · intro h0
    by_contra hne
    have hlt1 : i % n < n := Nat.mod_lt i (by omega)
    have hlt2 : j % n < n := Nat.mod_lt j (by omega)
    have hfi : f (i % n) = f i := p25_f_mod hper i
    have hfj : f (j % n) = f j := p25_f_mod hper j
    rcases lt_trichotomy (i % n) (j % n) with hlt | heq | hgt
    · have hord := hr.2.2 (i % n) (j % n) hlt1 hlt2 hlt
      rw [hfi, hfj] at hord
      have hz : azim (elV ul 0) (elV ul 1) w0 (f i) = azim (elV ul 0) (elV ul 1) w0 (f j) :=
        ((azim_eq_azim_iff hnc (hcol i) (hcol j)).trans
          (azim_eq_zero_iff_alt (hcol i) (hcol j)).symm).mpr h0
      linarith
    · exact hne heq
    · have hord := hr.2.2 (j % n) (i % n) hlt2 hlt1 hgt
      rw [hfj, hfi] at hord
      have hz : azim (elV ul 0) (elV ul 1) w0 (f j) = azim (elV ul 0) (elV ul 1) w0 (f i) :=
        ((azim_eq_azim_iff hnc (hcol j) (hcol i)).trans
          (azim_eq_zero_iff (hcol i) (hcol j)).symm).mpr h0
      linarith
  · intro hm
    rw [PERIODIC_EQ_IMAGE hn hper hm, azim_self]

theorem LEAF_RANK_AZIM_NZ (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hs : saturated V) (hp : Packing V) (hr : leaf_rank V ul w0 n f)
    (hn : 1 < n) (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) :
    ¬ (azim (elV ul 0) (elV ul 1) (f i) (f (i + 1)) = 0) := by
  rw [LEAF_RANK_AZIM_INJ V ul w0 n f i (i + 1) hs hp (by omega) hnc hr]
  exact MOD_INJ1_ALT_p25 (by omega) (by omega) (by norm_num) i

private theorem p25w5_toFinset3 {v0 v1 w : V3} (h01 : v0 ≠ v1) (h0w : v0 ≠ w) (h1w : v1 ≠ w)
    (hfin : ({v0, v1} ∪ {w} : Set V3).Finite) :
    hfin.toFinset = insert v0 (insert v1 ({w} : Finset V3)) := by
  ext z
  simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem p25w5_collinear3_line_affGe {v0 v1 w x : V3} (hcolx : Collinear3 v0 v1 x)
    (hw : ¬Collinear3 v0 v1 w) : x ∈ affGe ({v0, v1} : Set V3) ({w} : Set V3) := by
  have h01 : v0 ≠ v1 := ne₁₂_of_not_collinear hw
  have h0w : v0 ≠ w := ne₁₃_of_not_collinear hw
  have h1w : v1 ≠ w := ne₂₃_of_not_collinear hw
  have hfin : ({v0, v1} ∪ {w} : Set V3).Finite :=
    Set.Finite.union (Set.Finite.insert v0 (Set.finite_singleton v1)) (Set.finite_singleton w)
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := v0) (w := v1) h01.symm).1 hcolx
  have hv0 : v0 ∉ insert v1 ({w} : Finset V3) := by
    intro hcon
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcon
    rcases hcon with h | h
    · exact h01 h
    · exact h0w h
  have hv1 : v1 ∉ ({w} : Finset V3) := by
    intro hcon
    simp only [Finset.mem_singleton] at hcon
    exact h1w hcon
  rw [affGe, Set.mem_setOf_eq, Affsign]
  refine ⟨fun z => if z = v0 then 1 - c else if z = v1 then c else 0, hfin, ?_, ?_, ?_⟩
  · rw [p25w5_toFinset3 h01 h0w h1w hfin, Finset.sum_insert hv0, Finset.sum_insert hv1,
      Finset.sum_singleton]
    simp only [h01, h0w, h1w, h0w.symm, h1w.symm, if_neg (Ne.symm h01), if_neg (Ne.symm h0w),
      if_neg (Ne.symm h1w), if_pos rfl, reduceIte]
    linear_combination (norm := module) hc
  · intro z hz
    rw [Set.mem_singleton_iff.1 hz]
    simp only [h0w.symm, h1w.symm, if_neg, reduceIte]
    norm_num
  · rw [p25w5_toFinset3 h01 h0w h1w hfin, Finset.sum_insert hv0, Finset.sum_insert hv1,
      Finset.sum_singleton]
    simp only [h01, h0w, h1w, h0w.symm, h1w.symm, if_neg (Ne.symm h01), if_neg (Ne.symm h0w),
      if_neg (Ne.symm h1w), if_pos rfl, reduceIte]
    norm_num

theorem p25w5_affGt_le_affGe (s t : Set V3) : affGt s t ⊆ affGe s t := by
  intro v hv
  rcases hv with ⟨f, hf, hvec, hpos, hone⟩
  rw [affGe, Set.mem_setOf_eq, Affsign]
  exact ⟨f, hf, hvec, fun w hw => le_of_lt (hpos w hw), hone⟩

private theorem p25w5_azim_sym2 {u0 u1 a b : V3} (ha : ¬ Collinear3 u0 u1 a)
    (hb : ¬ Collinear3 u0 u1 b) : azim u0 u1 a b = 0 ↔ azim u0 u1 b a = 0 := by
  constructor
  · intro h
    rw [azim_compl ha hb, if_pos h]
  · intro h
    rw [azim_compl hb ha, if_pos h]

theorem MCELL_IN_WEDGE (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (X : Set V3) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V ul) n)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0)
    (hr : leaf_rank V ul w0 n f) (hm : X ∈ mcellSet V) (hnn : ¬ nullSet X)
    (he : {elV ul 0, elV ul 1} ∈ edgeX V X) :
    ∃ i, i < n ∧ X ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)) := by
  classical
  have hn0 : n ≠ 0 := by omega
  have hfleaf : ∀ j, f j ∈ s_leaf V ul := by
    intro j
    rw [← hr.1]
    exact ⟨j, Set.mem_univ _, rfl⟩
  have hleaf : ∀ j, leaf V [elV ul 0, elV ul 1, f j] := fun j =>
    s_leaf_leaf V ul (f j) (hfleaf j)
  have hcol : ∀ j, ¬ Collinear3 (elV ul 0) (elV ul 1) (f j) := by
    intro j
    have hg := GBEWYFX (V := V) (ul := [elV ul 0, elV ul 1, f j]) hp hs (hleaf j)
    simpa using hg
  have hfper0 : f n = f 0 := by rw [← Nat.zero_add n]; exact hr.2.1 0
  obtain ⟨v, hvX, hvavoid⟩ := MCELL_AVOID_LEAVES V ul X hp hs hnn hm

  have hncv : ¬ Collinear3 (elV ul 0) (elV ul 1) v := by
    intro hcolv
    exact hvavoid (f 0) (hfleaf 0) (p25w5_collinear3_line_affGe hcolv (hcol 0))

  have key : ∃ i, i < n ∧ v ∈ wedge (elV ul 0) (elV ul 1) (f i) (f (i + 1)) := by
    by_cases htop : v ∈ wedge (elV ul 0) (elV ul 1) (f (n - 1)) (f 0)
    ·
      refine ⟨n - 1, by omega, ?_⟩
      have hpred : (n - 1 + 1 : ℕ) = n := by omega
      rw [hpred, hfper0]
      exact htop
    ·
      have hz0 : azim (elV ul 0) (elV ul 1) (f (n - 1)) (f 0) ≠ 0 := by
        intro h0
        have hmod := (LEAF_RANK_AZIM_INJ V ul w0 n f (n - 1) 0 hs hp hn0 hnc hr).1 h0
        rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at hmod
        omega
      have hvmem : v ∈ wedgeGe (elV ul 0) (elV ul 1) (f 0) (f (n - 1)) := by
        have h1 : v ∈ (Set.univ : Set V3) \ wedge (elV ul 0) (elV ul 1) (f (n - 1)) (f 0) :=
          ⟨Set.mem_univ v, htop⟩
        have h2 := WEDGE_COMPLEMENT (elV ul 0) (elV ul 1) (f (n - 1)) (f 0) hz0
        rw [← h2]
        exact h1
      have hv0le : 0 ≤ azim (elV ul 0) (elV ul 1) (f 0) v := hvmem.1
      have hvle : azim (elV ul 0) (elV ul 1) (f 0) v ≤
          azim (elV ul 0) (elV ul 1) (f 0) (f (n - 1)) := hvmem.2
      have hv0lt : 0 < azim (elV ul 0) (elV ul 1) (f 0) v := by
        by_contra hcon
        push_neg at hcon
        have hz : azim (elV ul 0) (elV ul 1) (f 0) v = 0 := le_antisymm hcon hv0le
        have hgt : v ∈ affGt ({elV ul 0, elV ul 1} : Set V3) ({f 0} : Set V3) :=
          (azim_eq_zero_iff_alt (hcol 0) hncv).1 hz
        exact hvavoid (f 0) (hfleaf 0) (p25w5_affGt_le_affGe _ _ hgt)

      have hmax : ∃ m, m < n ∧
          azim (elV ul 0) (elV ul 1) (f 0) (f m) < azim (elV ul 0) (elV ul 1) (f 0) v ∧
          ∀ j, j < n →
            azim (elV ul 0) (elV ul 1) (f 0) (f j) < azim (elV ul 0) (elV ul 1) (f 0) v →
            j ≤ m := by
        have h0mem : (Finset.filter
            (fun i => azim (elV ul 0) (elV ul 1) (f 0) (f i) <
              azim (elV ul 0) (elV ul 1) (f 0) v) (Finset.Ico 0 n)).Nonempty := by
          refine ⟨0, ?_⟩
          rw [Finset.mem_filter, Finset.mem_Ico]
          exact ⟨by omega, by rw [azim_self]; exact hv0lt⟩
        have hmaxstep : ∃ m, m ∈ Finset.filter
            (fun i => azim (elV ul 0) (elV ul 1) (f 0) (f i) <
              azim (elV ul 0) (elV ul 1) (f 0) v) (Finset.Ico 0 n) ∧
            ∀ j ∈ Finset.filter
              (fun i => azim (elV ul 0) (elV ul 1) (f 0) (f i) <
                azim (elV ul 0) (elV ul 1) (f 0) v) (Finset.Ico 0 n), j ≤ m :=
          ⟨Finset.max' _ h0mem, Finset.max'_mem _ h0mem, fun j hj => Finset.le_max' _ _ hj⟩
        obtain ⟨m, hmmem, hmub⟩ := hmaxstep
        rw [Finset.mem_filter, Finset.mem_Ico] at hmmem
        refine ⟨m, hmmem.1.2, hmmem.2, fun j hj hjaz =>
          hmub j (by rw [Finset.mem_filter, Finset.mem_Ico]; exact ⟨by omega, hjaz⟩)⟩
      obtain ⟨m, hm_lt, hm_az, hm_ub⟩ := hmax

      have hSUCm : m + 1 < n := by
        by_contra hcon
        have hmeq : m = n - 1 := by omega
        subst hmeq
        linarith
      have hv1 : 0 < azim (elV ul 0) (elV ul 1) (f m) v := by
        have hshift1 := AZIM_BASE_SHIFT_LE (elV ul 0) (elV ul 1) (f 0) (f m) (f m) v
          (hcol 0) (hcol m) (hcol m) hncv (le_refl _) (le_of_lt hm_az)
        rw [azim_self] at hshift1
        linarith
      have hv2 : azim (elV ul 0) (elV ul 1) (f m) v <
          azim (elV ul 0) (elV ul 1) (f m) (f (m + 1)) := by
        have hnotSUC : ¬ (azim (elV ul 0) (elV ul 1) (f 0) (f (m + 1)) <
            azim (elV ul 0) (elV ul 1) (f 0) v) := by
          intro hcon
          exact absurd (hm_ub (m + 1) hSUCm hcon) (by omega)
        have hvSle : azim (elV ul 0) (elV ul 1) (f 0) v ≤
            azim (elV ul 0) (elV ul 1) (f 0) (f (m + 1)) := le_of_not_gt hnotSUC
        have h5w : azim (elV ul 0) (elV ul 1) w0 (f 0) ≤
            azim (elV ul 0) (elV ul 1) w0 (f m) := by
          rcases Nat.eq_zero_or_pos m with hm0 | hm0
          · rw [hm0]
          · exact le_of_lt (hr.2.2 0 m (by omega) (by omega) hm0)
        have h6w : azim (elV ul 0) (elV ul 1) w0 (f 0) ≤
            azim (elV ul 0) (elV ul 1) w0 (f (m + 1)) :=
          le_of_lt (hr.2.2 0 (m + 1) (by omega) (by omega) (by omega))
        have hshift2 := AZIM_BASE_SHIFT_LE (elV ul 0) (elV ul 1) w0 (f 0) (f m) (f (m + 1))
          hnc (hcol 0) (hcol m) (hcol (m + 1)) h5w h6w
        have hwle : azim (elV ul 0) (elV ul 1) w0 (f m) ≤
            azim (elV ul 0) (elV ul 1) w0 (f (m + 1)) :=
          le_of_lt (hr.2.2 m (m + 1) hm_lt hSUCm (by omega))
        have h6' : azim (elV ul 0) (elV ul 1) (f 0) (f m) ≤
            azim (elV ul 0) (elV ul 1) (f 0) (f (m + 1)) := by linarith
        have hne : azim (elV ul 0) (elV ul 1) (f 0) (f (m + 1)) ≠
            azim (elV ul 0) (elV ul 1) (f 0) v := by
          intro heq
          have hzero : azim (elV ul 0) (elV ul 1) (f 0) (f (m + 1)) =
              azim (elV ul 0) (elV ul 1) (f 0) v ↔
              azim (elV ul 0) (elV ul 1) (f (m + 1)) v = 0 :=
            (azim_eq_azim_iff (hcol 0) (hcol (m + 1)) hncv).trans
              (azim_eq_zero_iff_alt (hcol (m + 1)) hncv).symm
          have h2 : azim (elV ul 0) (elV ul 1) v (f (m + 1)) = 0 :=
            (p25w5_azim_sym2 hncv (hcol (m + 1))).2 (hzero.1 heq)
          have h3 : v ∈ affGt ({elV ul 0, elV ul 1} : Set V3) ({f (m + 1)} : Set V3) :=
            (azim_eq_zero_iff hncv (hcol (m + 1))).1 h2
          exact hvavoid (f (m + 1)) (hfleaf (m + 1)) (p25w5_affGt_le_affGe _ _ h3)
        have hshiftO := AZIM_BASE_SHIFT_LE (elV ul 0) (elV ul 1) (f 0) (f m) v (f (m + 1))
          (hcol 0) (hcol m) hncv (hcol (m + 1)) (le_of_lt hm_az) h6'
        have hdiff : 0 < azim (elV ul 0) (elV ul 1) (f m) (f (m + 1)) -
            azim (elV ul 0) (elV ul 1) (f m) v := by
          rw [← hshiftO]
          by_contra hcon
          have hcon2 : azim (elV ul 0) (elV ul 1) (f 0) (f (m + 1)) -
              azim (elV ul 0) (elV ul 1) (f 0) v ≤ 0 := le_of_not_gt hcon
          have hCle : azim (elV ul 0) (elV ul 1) (f 0) (f (m + 1)) ≤
              azim (elV ul 0) (elV ul 1) (f 0) v := by linarith
          exact hne (le_antisymm hCle hvSle)
        linarith
      have hwmem : ¬ Collinear3 (elV ul 0) (elV ul 1) v ∧
          0 < azim (elV ul 0) (elV ul 1) (f m) v ∧
          azim (elV ul 0) (elV ul 1) (f m) v <
            azim (elV ul 0) (elV ul 1) (f m) (f (m + 1)) :=
        ⟨hncv, hv1, hv2⟩
      exact ⟨m, hm_lt, hwmem⟩
  obtain ⟨i, hi, hvw⟩ := key
  exact ⟨i, hi, BDXKHTW hs hp (hleaf i) (hleaf (i + 1)) hm he
    (LEAF_RANK_AZIM_NZ V ul w0 n f i hs hp hr hn hnc) ⟨v, hvX, hvw⟩⟩

theorem LEAF_RANK_REUHADY (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V ul) n)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hr : leaf_rank V ul w0 n f) :
    azim_mcell V f (elV ul 0) (elV ul 1) i =
      azim (elV ul 0) (elV ul 1) (f i) (f (i + 1)) := by

  have hm : ∀ j, f j ∈ s_leaf V ul := by
    intro j
    have h1 : f j ∈ f '' (Set.univ : Set ℕ) := ⟨j, Set.mem_univ _, rfl⟩
    rw [hr.1] at h1
    exact h1
  have hleaf : ∀ j, leaf V [elV ul 0, elV ul 1, f j] := fun j => (hm j).1
  have hnz := LEAF_RANK_AZIM_NZ V ul w0 n f i hs hp hr hn hnc
  have hvne : f i ≠ f (i + 1) := by
    intro h
    rw [h] at hnz
    exact hnz (azim_self _ _ _)
  show setSum
      {X | X ∈ mcellSet V ∧ {elV ul 0, elV ul 1} ∈ edgeX V X ∧
        X ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))}
      (fun X => dihX V X (elV ul 0, elV ul 1)) =
    azim (elV ul 0) (elV ul 1) (f i) (f (i + 1))
  exact REUHADY V (elV ul 0) (elV ul 1) (f i) (f (i + 1)) hs hp (hleaf i)
    (hleaf (i + 1)) hvne

theorem LEAF_RANK_GG_SUM (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V ul) n) (h0 : elV ul 0 ∈ V) (h1 : elV ul 1 ∈ V)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hr : leaf_rank V ul w0 n f) :
    ∑ i ∈ Finset.Icc 0 (n - 1), gg_mcell V f (elV ul 0) (elV ul 1) i =
      setSum {X | X ∈ mcellSet V ∧ {elV ul 0, elV ul 1} ∈ edgeX V X} fun X =>
        gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {elV ul 0, elV ul 1} X := by
  classical
  have _ := h0
  have _ := h1
  simp only [gg_mcell]
  have hSfin : ({X : Set V3 | X ∈ mcellSet V ∧ {elV ul 0, elV ul 1} ∈ edgeX V X}).Finite :=
    FINITE_EDGE_X2 V {elV ul 0, elV ul 1} (elV ul 0) (elV ul 1) hp hs rfl
  have hnotnull : ∀ Y : Set V3, {elV ul 0, elV ul 1} ∈ edgeX V Y → ¬ nullSet Y := by
    intro Y hY hnull
    obtain ⟨a, b, -, ha, -, -⟩ := hY
    rw [VX, if_pos hnull] at ha
    exact ha
  have hdisj : ∀ i j, i < n → j < n → i ≠ j →
      ({X : Set V3 | X ∈ mcellSet V ∧ {elV ul 0, elV ul 1} ∈ edgeX V X ∧
          X ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))} ∩
        {X : Set V3 | X ∈ mcellSet V ∧ {elV ul 0, elV ul 1} ∈ edgeX V X ∧
          X ⊆ wedgeGe (elV ul 0) (elV ul 1) (f j) (f (j + 1))}) = ∅ := by
    intro i j hi hj hij
    rw [Set.eq_empty_iff_forall_notMem]
    rintro X ⟨⟨hXm, hXe, hXW⟩, ⟨-, -, hXW'⟩⟩
    exact hij (MCELL_WEDGE_UNIQUE V ul w0 n f X hp hs hsize hnc hr hXm
      (hnotnull X hXe) hXe i j hi hj hXW hXW')
  have hsum_union : ∀ A B : Set (Set V3), A.Finite → B.Finite → A ∩ B = ∅ →
      setSum (A ∪ B) (fun X => gammaX V X lmfun * criticalWeight V X +
          betaBumpV1 V {elV ul 0, elV ul 1} X) =
        setSum A (fun X => gammaX V X lmfun * criticalWeight V X +
          betaBumpV1 V {elV ul 0, elV ul 1} X) +
        setSum B (fun X => gammaX V X lmfun * criticalWeight V X +
          betaBumpV1 V {elV ul 0, elV ul 1} X) := by
    intro A B hA hB hAB
    have hU : (A ∪ B).Finite := hA.union hB
    rw [setSum, dif_pos hU, setSum, dif_pos hA, setSum, dif_pos hB,
      Set.Finite.toFinset_union hA hB hU, Finset.sum_union]
    rw [Finset.disjoint_iff_inter_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Finset.mem_inter] at hx
    have hmem : x ∈ A ∩ B := ⟨hA.mem_toFinset.mp hx.1, hB.mem_toFinset.mp hx.2⟩
    rw [hAB] at hmem
    exact hmem
  have key : ∀ t : Finset ℕ, (∀ i ∈ t, i < n) →
      ∑ i ∈ t, setSum {X : Set V3 | X ∈ mcellSet V ∧
          {elV ul 0, elV ul 1} ∈ edgeX V X ∧
          X ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))}
        (fun X => gammaX V X lmfun * criticalWeight V X +
          betaBumpV1 V {elV ul 0, elV ul 1} X) =
      setSum (⋃ i ∈ (t : Set ℕ), {X : Set V3 | X ∈ mcellSet V ∧
          {elV ul 0, elV ul 1} ∈ edgeX V X ∧
          X ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))})
        (fun X => gammaX V X lmfun * criticalWeight V X +
          betaBumpV1 V {elV ul 0, elV ul 1} X) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        intro _
        simp [setSum]
    | insert a t ha ih =>
        intro ht
        rw [Finset.sum_insert ha, ih (fun i hi => ht i (Finset.mem_insert_of_mem hi))]
        have ha_lt : a < n := ht a (Finset.mem_insert_self a t)
        rw [Finset.coe_insert, Set.biUnion_insert]
        have hBfin : (⋃ i ∈ ((t : Finset ℕ) : Set ℕ), {X : Set V3 | X ∈ mcellSet V ∧
            {elV ul 0, elV ul 1} ∈ edgeX V X ∧
            X ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))}).Finite :=
          hSfin.subset (fun X hX => by
            rw [Set.mem_iUnion] at hX
            obtain ⟨i, hi⟩ := hX
            rw [Set.mem_iUnion] at hi
            obtain ⟨-, hXi⟩ := hi
            exact ⟨hXi.1, hXi.2.1⟩)
        have hAf : ({X : Set V3 | X ∈ mcellSet V ∧ {elV ul 0, elV ul 1} ∈ edgeX V X ∧
            X ⊆ wedgeGe (elV ul 0) (elV ul 1) (f a) (f (a + 1))}).Finite :=
          hSfin.subset (fun X hX => ⟨hX.1, hX.2.1⟩)
        have hAB : ({X : Set V3 | X ∈ mcellSet V ∧ {elV ul 0, elV ul 1} ∈ edgeX V X ∧
            X ⊆ wedgeGe (elV ul 0) (elV ul 1) (f a) (f (a + 1))} ∩
            (⋃ i ∈ ((t : Finset ℕ) : Set ℕ), {X : Set V3 | X ∈ mcellSet V ∧
              {elV ul 0, elV ul 1} ∈ edgeX V X ∧
              X ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))})) = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          rintro X ⟨hXa, hXU⟩
          rw [Set.mem_iUnion] at hXU
          obtain ⟨i, hi⟩ := hXU
          rw [Set.mem_iUnion] at hi
          obtain ⟨hit, hXi⟩ := hi
          have hi_lt : i < n := ht i (Finset.mem_insert_of_mem hit)
          have hia : a ≠ i := by
            intro hEq
            exact ha (hEq ▸ hit)
          have hd := hdisj a i ha_lt hi_lt hia
          rw [Set.eq_empty_iff_forall_notMem] at hd
          exact hd X ⟨hXa, hXi⟩
        rw [hsum_union _ _ hAf hBfin hAB]
  have hcover : (⋃ i ∈ ((Finset.Icc 0 (n - 1) : Finset ℕ) : Set ℕ),
      {X : Set V3 | X ∈ mcellSet V ∧ {elV ul 0, elV ul 1} ∈ edgeX V X ∧
        X ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))}) =
      {X : Set V3 | X ∈ mcellSet V ∧ {elV ul 0, elV ul 1} ∈ edgeX V X} := by
    ext X
    constructor
    · intro hX
      rw [Set.mem_iUnion] at hX
      obtain ⟨i, hi⟩ := hX
      rw [Set.mem_iUnion] at hi
      obtain ⟨-, hXi⟩ := hi
      exact ⟨hXi.1, hXi.2.1⟩
    · intro hX
      obtain ⟨i, hi, hWi⟩ := MCELL_IN_WEDGE V ul w0 n f X hn hp hs hsize hnc hr
        hX.1 (hnotnull X hX.2) hX.2
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      refine Set.mem_iUnion.mpr ⟨?_, ⟨hX.1, hX.2, hWi⟩⟩
      rw [Finset.mem_coe, Finset.mem_Icc]
      omega
  have hind := key (Finset.Icc 0 (n - 1)) (fun i hi => by
    rw [Finset.mem_Icc] at hi
    omega)
  rw [hind, hcover]

private theorem p25_dihV_ne_zero_of_not_coplanar (v0 v1 w1 w2 : V3)
    (hnc : ¬ Coplanar ({v0, v1, w1, w2} : Set V3)) :
    dihV v0 v1 w1 w2 ≠ 0 := by
  classical

  have axisLine : ∀ x : V3, Collinear3 v0 v1 x →
      x ∈ (affineSpan ℝ ({v0, v1} : Set V3)) := by
    intro x hx
    have hv : v1 ≠ v0 := by
      intro he
      have hset : ({v0, v1, w1, w2} : Set V3) = ({v0, w1, w2} : Set V3) := by
        rw [he]; ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      exact hnc (by rw [hset]; exact coplanar_triple v0 w1 w2)
    obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := v0) (w := v1) (w1 := x) hv).mp hx
    have hmem := smul_vsub_vadd_mem_affineSpan_pair (k := ℝ) (p₁ := v0) (p₂ := v1) (r := c)
    have heq : (c • (v1 -ᵥ v0) +ᵥ v0 : V3) = x := by
      rw [vadd_eq_add, vsub_eq_sub, ← hc]; abel
    rwa [heq] at hmem

  have copPlane : ∀ x y : V3, Collinear3 v0 v1 x →
      Coplanar ({v0, v1, x, y} : Set V3) := by
    intro x y hx
    refine ⟨v0, v1, y, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with hpe | hpe | hpe | hpe
    · rw [hpe]; exact mem_affineSpan ℝ (by simp)
    · rw [hpe]; exact mem_affineSpan ℝ (by simp)
    · rw [hpe]
      exact SetLike.le_def.mp (affineSpan_mono ℝ (by
        intro q hq; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢; tauto))
        (axisLine x hx)
    · rw [hpe]; exact mem_affineSpan ℝ (by simp)
  have h1 : ¬ Collinear3 v0 v1 w1 := fun hc => hnc (copPlane w1 w2 hc)
  have h2 : ¬ Collinear3 v0 v1 w2 := by
    intro hc
    have hset : ({v0, v1, w1, w2} : Set V3) = ({v0, v1, w2, w1} : Set V3) := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact hnc (by rw [hset]; exact copPlane w2 w1 hc)
  intro hdih
  rcases lt_or_ge (azim v0 v1 w1 w2) Real.pi with hlt | hge
  · have hazi : azim v0 v1 w1 w2 = 0 := by
      rw [azim_dihv_same h1 h2 hlt]; exact hdih
    have hw1gt : w1 ∈ affGt ({v0, v1} : Set V3) {w2} := (azim_eq_zero_iff h1 h2).mp hazi
    have hwv : v0 ≠ v1 := fun he => h1 (collinear3_of_eq he.symm)
    have hw20 : w2 ≠ v0 := fun he => h2 (collinear3_pair_left he)
    have hw21 : w2 ≠ v1 := fun he => h2 (collinear3_pair_right he)
    obtain ⟨c, -, h, hcomb⟩ :=
      (affGt_pair_iff (v0 := v0) (v1 := v1) (x := w2) (y := w1) hwv hw20 hw21) |>.mp hw1gt
    refine hnc ⟨v0, v1, w2, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with hpe | hpe | hpe | hpe
    · rw [hpe]; exact mem_affineSpan ℝ (by simp)
    · rw [hpe]; exact mem_affineSpan ℝ (by simp)
    · rw [hpe]
      have hw2mem : w2 ∈ (affineSpan ℝ ({v0, v1, w2} : Set V3)) :=
        mem_affineSpan (k := ℝ) (by simp : w2 ∈ ({v0, v1, w2} : Set V3))
      have hw1eq : (w1 - w2 : V3) = (1 - c - h) • (v0 - w2) + h • (v1 - w2) := by
        rw [show (w1 : V3) = v0 + (w1 - v0) from by abel, hcomb]; module
      have hvv : (w1 - w2 : V3) ∈ vectorSpan ℝ ({v0, v1, w2} : Set V3) := by
        rw [hw1eq, vectorSpan_eq_span_vsub_set_right ℝ (show w2 ∈ ({v0, v1, w2} : Set V3) from
          by simp)]
        have himg1 : (v0 -ᵥ w2 : V3) ∈
            (fun x : V3 => x -ᵥ w2) '' ({v0, v1, w2} : Set V3) := ⟨v0, by simp, rfl⟩
        have himg2 : (v1 -ᵥ w2 : V3) ∈
            (fun x : V3 => x -ᵥ w2) '' ({v0, v1, w2} : Set V3) := ⟨v1, by simp, rfl⟩
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span himg1))
          (Submodule.smul_mem _ _ (Submodule.subset_span himg2))
      have hres := vadd_mem_affineSpan_of_mem_affineSpan_of_mem_vectorSpan hw2mem hvv
      rwa [vadd_eq_add, sub_add_cancel] at hres
    · rw [hpe]; exact mem_affineSpan ℝ (by simp)
  · have hazi := azim_dihv_compl h1 h2 hge
    rw [hdih] at hazi
    have h2pi := azim_lt_two_pi v0 v1 w1 w2
    linarith

theorem MCELL2_DIHX_POS (V : Set V3) (X : Set V3) (ul : List V3) (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul) (hX : X = mcell2 V ul)
    (he : {elV ul 0, elV ul 1} ∈ edgeX V X) :
    0 < dihX V X (elV ul 0, elV ul 1) := by

  subst hX
  have hn : ¬ nullSet (mcell2 V ul) := by
    intro hnull
    rw [BumpP4.MCELL2] at hnull
    have hempt := BumpP4.RIJRIED V ul 2 hnull
    rw [← BumpP4.MCELL2] at hempt
    rw [hempt] at he
    exact Set.notMem_empty _ he
  rw [MCELL2_DIHX V (mcell2 V ul) ul hs hp hb rfl hn]
  refine lt_of_le_of_ne ?_ ?_
  · simp only [dihV, Kepler.Geom.arcV]
    exact Real.arccos_nonneg _
  · exact (p25_dihV_ne_zero_of_not_coplanar _ _ _ _
      (NOT_COPLANAR_EXTREME_MCELL2 V ul hp hs hb hn)).symm

private theorem p25_truncate_take (ul : List V3) (j : ℕ) (hj : j + 1 ≤ ul.length) :
    truncateSimplex j ul = ul.take (j + 1) := by
  have hwit : ∃ vl : List V3, vl.length = j + 1 ∧ initialSublist vl ul :=
    ⟨ul.take (j + 1), by rw [List.length_take]; omega,
      ⟨ul.drop (j + 1), (List.take_append_drop (j + 1) ul).symm⟩⟩
  set eps := Classical.epsilon
    fun vl : List V3 => vl.length = j + 1 ∧ initialSublist vl ul with he
  obtain ⟨htl, w, hzl⟩ := Classical.epsilon_spec hwit
  rw [← he] at htl hzl
  have hkey : ul.take eps.length = eps := by
    rw [hzl, p25_take_cancel _ (Nat.le_refl _), List.take_length]
  show eps = ul.take (j + 1)
  rw [← hkey, htl]

private theorem p25_null_conv3 (a b c : V3) :
    nullSet (convexHull ℝ ({a, b, c} : Set V3)) := by
  refine measure_mono_null (convexHull_subset_affineSpan (s := ({a, b, c} : Set V3))) ?_
  exact Measure.addHaar_affineSubspace volume (affineSpan ℝ ({a, b, c} : Set V3))
    (p25_affineSpan_three_ne_top a b c)

private theorem p25_set4_dedup {α : Type*} {a b c d : α}
    (h : Set.ncard ({a, b, c, d} : Set α) ≠ 4) :
    ({a, b, c, d} : Set α) ⊆ ({a, c, d} : Set α) ∨
      ({a, b, c, d} : Set α) ⊆ ({a, b, d} : Set α) ∨
      ({a, b, c, d} : Set α) ⊆ ({a, b, c} : Set α) ∨
      ({a, b, c, d} : Set α) ⊆ ({b, c, d} : Set α) := by
  have hle3 : Set.ncard ({a, b, c, d} : Set α) ≤ 3 := by
    have e1 := Set.ncard_insert_le a ({b, c, d} : Set α)
    have e2 := Set.ncard_insert_le b ({c, d} : Set α)
    have e3 := Set.ncard_insert_le c ({d} : Set α)
    have e4 : Set.ncard ({d} : Set α) = 1 := Set.ncard_singleton d
    omega
  have hdup : a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by
    by_contra hall
    push_neg at hall
    have h4 : Set.ncard ({a, b, c, d} : Set α) = 4 := by
      rw [Set.ncard_insert_of_notMem (show a ∉ ({b, c, d} : Set α) from by
        simp [hall.1, hall.2.1, hall.2.2.1]),
        Set.ncard_insert_of_notMem (show b ∉ ({c, d} : Set α) from by
          simp [hall.2.2.2.1, hall.2.2.2.2.1]),
        Set.ncard_insert_of_notMem (show c ∉ ({d} : Set α) from by
          simp [hall.2.2.2.2.2]),
        Set.ncard_singleton]
    omega
  rcases hdup with rfl | rfl | rfl | rfl | rfl | rfl
  · refine Or.inl fun q hq => ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
    tauto
  · refine Or.inr (Or.inl fun q hq => ?_)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
    tauto
  · refine Or.inr (Or.inr (Or.inl fun q hq => ?_))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
    tauto
  · refine Or.inr (Or.inl fun q hq => ?_)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
    tauto
  · refine Or.inr (Or.inr (Or.inl fun q hq => ?_))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
    tauto
  · refine Or.inr (Or.inr (Or.inl fun q hq => ?_))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
    tauto

theorem MCELL3_CONVEX_HULL (V : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul)
    (hn : ¬ nullSet (mcell3 V ul)) :
    mcell3 V ul =
      convexHull ℝ ({elV ul 0, elV ul 1, elV ul 2, mxi V ul} : Set V3) := by
  have hlen : ul.length = 4 := hb.1
  rcases ul with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, t⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · have ht : t = [] := by
      cases t with
      | nil => rfl
      | cons a tl => simp at hlen
    subst ht
    have htr : truncateSimplex 2 [u0, u1, u2, u3] =
        [elV [u0, u1, u2, u3] 0, elV [u0, u1, u2, u3] 1, elV [u0, u1, u2, u3] 2] := by
      rw [p25_truncate_take _ 2 (by simp)]
      rfl
    by_cases hlt : hl (truncateSimplex 2 [u0, u1, u2, u3]) < Real.sqrt 2 ∧
        Real.sqrt 2 ≤ hl [u0, u1, u2, u3]
    · have heq : mcell3 V [u0, u1, u2, u3] =
          convexHull ℝ (setOfList (truncateSimplex 2 [u0, u1, u2, u3]) ∪
            {mxi V [u0, u1, u2, u3]}) := by
        unfold mcell3
        rw [if_pos hlt]
      rw [heq, htr]
      congr 1
      ext q
      simp only [Set.mem_union, Set.mem_singleton_iff, setOfList, Set.mem_setOf_eq,
        List.mem_cons, Set.mem_insert_iff]
      tauto
    · have heq : mcell3 V [u0, u1, u2, u3] = ∅ := by
        unfold mcell3
        rw [if_neg hlt]
      rw [heq] at hn
      exact absurd measure_empty hn

theorem MCELL3_DIHX_POS (V : Set V3) (X : Set V3) (ul : List V3) (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul) (hX : X = mcell3 V ul)
    (he : {elV ul 0, elV ul 1} ∈ edgeX V X) :
    0 < dihX V X (elV ul 0, elV ul 1) := by
  subst hX

  have hn : ¬ nullSet (mcell3 V ul) := by
    intro hnull
    rw [BumpP4.MCELL3] at hnull
    have hempt := BumpP4.RIJRIED V ul 3 hnull
    rw [← BumpP4.MCELL3] at hempt
    rw [hempt] at he
    exact Set.notMem_empty _ he

  obtain ⟨vl, hbv, hu0, hu1, hXv⟩ := MCELL3_EDGE_FIRST hs hp hb he
  have hn3 : ¬ nullSet (mcell3 V vl) := by rw [← hXv]; exact hn
  have hini : initialSublist [elV vl 0, elV vl 1] vl :=
    INITIAL_SUBLIST_2 vl (by simpa using hbv.1)
  have e0 : elV ul 0 = elV vl 0 := hu0
  have e1 : elV ul 1 = elV vl 1 := hu1
  have hpre : [elV ul 0, elV ul 1] = [elV vl 0, elV vl 1] := by rw [e0, e1]
  have hini' : initialSublist [elV ul 0, elV ul 1] vl := by rw [hpre]; exact hini

  have hXeq : mcell3 V ul = mcell 3 V vl := by rw [hXv, BumpP4.MCELL3]
  have hq1 : (cellParamsD V (mcell3 V ul) [elV ul 0, elV ul 1]).1 = 3 :=
    MCELL_CELL_PARAMETERS_D_EXIST V vl [elV ul 0, elV ul 1] 3 (mcell3 V ul)
      (by norm_num) hp hs hXeq hbv hini' hn
  have heps := Classical.epsilon_spec (p := fun p : ℕ × List V3 =>
    p.1 ≤ 4 ∧ barV V 3 p.2 ∧ mcell3 V ul = mcell p.1 V p.2 ∧
      initialSublist [elV ul 0, elV ul 1] p.2)
    ⟨(3, vl), by norm_num, hbv, hXeq, hini'⟩
  have hb1 : barV V 3 (cellParamsD V (mcell3 V ul) [elV ul 0, elV ul 1]).2 := heps.2.1
  have hXw : mcell3 V ul = mcell (cellParamsD V (mcell3 V ul) [elV ul 0, elV ul 1]).1
      V (cellParamsD V (mcell3 V ul) [elV ul 0, elV ul 1]).2 := heps.2.2.1
  rw [hq1] at hXw
  have hnq : ¬ nullSet
      (mcell 3 V (cellParamsD V (mcell3 V ul) [elV ul 0, elV ul 1]).2) := by
    rw [← hXw]; exact hn
  have hnq2 : ¬ nullSet
      (mcell3 V (cellParamsD V (mcell3 V ul) [elV ul 0, elV ul 1]).2) := by
    rw [BumpP4.MCELL3]; exact hnq
  rw [dihX, if_neg hn]
  simp only [hq1, if_true, dihu3]
  refine lt_of_le_of_ne ?_ ?_
  · simp only [dihV, Kepler.Geom.arcV]
    exact Real.arccos_nonneg _
  ·

    refine (p25_dihV_ne_zero_of_not_coplanar _ _ _ _ ?_).symm
    intro hcp
    obtain ⟨a, b, c, hsub⟩ := hcp
    refine hnq2 ?_
    rw [MCELL3_CONVEX_HULL V (cellParamsD V (mcell3 V ul) [elV ul 0, elV ul 1]).2 hp hs
      hb1 hnq2]
    exact measure_mono_null (convexHull_min hsub (AffineSubspace.convex _))
      (Measure.addHaar_affineSubspace volume (affineSpan ℝ ({a, b, c} : Set V3))
        (p25_affineSpan_three_ne_top a b c))

theorem MCELL3_DOMAIN (V : Set V3) (ul : List V3) (hs : saturated V) (hp : Packing V)
    (hb : barV V 3 ul) (hn : ¬ nullSet (mcell3 V ul)) :
    ¬ Collinear3 (elV ul 0) (elV ul 1) (elV ul 2) ∧
      2 ≤ dist (elV ul 1) (elV ul 2) ∧ 2 ≤ dist (elV ul 0) (elV ul 2) ∧
      2 ≤ dist (elV ul 0) (elV ul 1) ∧
      dist (elV ul 1) (elV ul 2) < 2 * Real.sqrt 2 ∧
      dist (elV ul 0) (elV ul 2) < 2 * Real.sqrt 2 ∧
      dist (elV ul 0) (elV ul 1) < 2 * Real.sqrt 2 ∧
      eta_y (dist (elV ul 0) (elV ul 1)) (dist (elV ul 0) (elV ul 2))
          (dist (elV ul 1) (elV ul 2)) < Real.sqrt 2 := by

  have hmc : hl (truncateSimplex 2 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul := by
    by_cases h : hl (truncateSimplex 2 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul
    · exact h
    · exfalso
      apply hn
      unfold mcell3
      rw [if_neg h]
      exact measure_empty
  have hb2 : barV V 2 (truncateSimplex 2 ul) :=
    TRUNCATE_SIMPLEX_BARV V 2 3 ul hb (by omega)
  have hleaf : leaf V (truncateSimplex 2 ul) := ⟨hb2, hmc.1⟩
  have htr : truncateSimplex 2 ul = [elV ul 0, elV ul 1, elV ul 2] := by
    rw [BARV3_TRUNC2 hb]
    simp [elV]
  have hl3 : leaf V [elV ul 0, elV ul 1, elV ul 2] := by
    rwa [← htr]
  set a : V3 := elV ul 0 with ha
  set b : V3 := elV ul 1 with hb'
  set c : V3 := elV ul 2 with hc'
  have hl3' : leaf V [a, b, c] := by
    simpa [ha, hb', hc'] using hl3
  have hnc : ¬ Collinear3 a b c := by
    intro hcol
    exact GBEWYFX (V := V) (ul := [a, b, c]) hp hs hl3' (by simpa using hcol)
  have hab : a ≠ b := ne₁₂_of_not_collinear hnc
  have hac : a ≠ c := ne₁₃_of_not_collinear hnc
  have hbc : b ≠ c := ne₂₃_of_not_collinear hnc
  have haff : ¬ affineDependent ({a, b, c} : Set V3) := p25_not_affdep3 hab hac hbc hnc
  have hset : setOfList [a, b, c] = ({a, b, c} : Set V3) := by
    ext q; simp [setOfList]
  have hrad : radV ({a, b, c} : Set V3) < Real.sqrt 2 := by
    have h2 : hl [a, b, c] < Real.sqrt 2 := hl3'.2
    rw [hl, hset] at h2
    exact h2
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
  have hbc2 : dist b c < 2 * Real.sqrt 2 := by linarith
  have hac2 : dist a c < 2 * Real.sqrt 2 := by linarith
  have hab2 : dist a b < 2 * Real.sqrt 2 := by linarith
  have hsub : setOfList [a, b, c] ⊆ V := BARV_SUBSET V 2 [a, b, c] hl3'.1
  have hmemV : ∀ p ∈ ({a, b, c} : Set V3), p ∈ V := by
    intro p hp'
    rw [← hset] at hp'
    exact hsub hp'
  refine ⟨hnc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hp.dist_ge_two (hmemV b (by simp)) (hmemV c (by simp)) hbc
  · exact hp.dist_ge_two (hmemV a (by simp)) (hmemV c (by simp)) hac
  · exact hp.dist_ge_two (hmemV a (by simp)) (hmemV b (by simp)) hab
  · exact hbc2
  · exact hac2
  · exact hab2
  · rw [← RADV_ETAY a b c hnc]; exact hrad

/-- HOL `TSKAJXY_3`: nonnegativity `gammaX V X lmfun ≥ 0` on non-null 3-cells `mcell3 V ul`. -/
theorem TSKAJXY_3 (V : Set V3) (X : Set V3) (ul : List V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hs : saturated V) (hp : Packing V)
    (hb : barV V 3 ul) (hX : X = mcell3 V ul) (hn : ¬ nullSet X) :
    gammaX V X lmfun ≥ 0 := by

  have _ := hn
  exact TSKAJXY034W2.p21h_cell3_branch (V := V) (X := X) hs hp
    (cell3_from_ineq_thm hnl.1) hb (i := 3) rfl (by rw [hX, BumpP4.MCELL3])

theorem MCELL4_LEAF2 (V : Set V3) (ul : List V3) (hp : Packing V) (hs : saturated V)
    (hb : barV V 3 ul) (hn : ¬ nullSet (mcell4 V ul)) :
    leaf V [elV ul 0, elV ul 1, elV ul 2] := by
  by_cases hlt : hl ul < Real.sqrt 2
  · refine ⟨?_, ?_⟩
    · have hbar : barV V 2 (truncateSimplex 2 ul) :=
        TRUNCATE_SIMPLEX_BARV V 2 3 ul hb (by omega)
      rw [BARV3_TRUNC2 hb] at hbar
      exact hbar
    · have hdec := HL_DECREASE V ul 3 2 hp hb (by omega)
      rw [BARV3_TRUNC2 hb] at hdec
      have hlist : [elV ul 0, elV ul 1, elV ul 2]
          = [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] := rfl
      rw [hlist]
      linarith
  · exfalso
    have heq : mcell4 V ul = ∅ := by unfold mcell4; rw [if_neg hlt]
    rw [heq] at hn
    exact absurd measure_empty hn

theorem MCELL4_CONVEX_HULL (V : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) (hn : ¬ nullSet (mcell4 V ul)) :
    mcell4 V ul = convexHull ℝ ({elV ul 0, elV ul 1, elV ul 2, elV ul 3} : Set V3) := by
  by_cases hlt : hl ul < Real.sqrt 2
  · have heq : mcell4 V ul = convexHull ℝ (setOfList ul) := by
      unfold mcell4
      rw [if_pos hlt]
    rw [heq, BARV3_SET_OF_LIST4 V ul hp hb]
  · have heq : mcell4 V ul = ∅ := by
      unfold mcell4
      rw [if_neg hlt]
    rw [heq] at hn
    exact absurd measure_empty hn

theorem MCELL4_CARD4 (V : Set V3) (ul : List V3) (hp : Packing V) (hs : saturated V)
    (hb : barV V 3 ul) (hn : ¬ nullSet (mcell4 V ul)) :
    Set.ncard ({elV ul 0, elV ul 1, elV ul 2, elV ul 3} : Set V3) = 4 := by
  by_contra hcon
  have hcv := MCELL4_CONVEX_HULL V ul hp hs hb hn
  refine hn ?_
  rw [hcv]
  rcases p25_set4_dedup hcon with hsub | hsub | hsub | hsub
  · exact measure_mono_null (convexHull_mono hsub) (p25_null_conv3 _ _ _)
  · exact measure_mono_null (convexHull_mono hsub) (p25_null_conv3 _ _ _)
  · exact measure_mono_null (convexHull_mono hsub) (p25_null_conv3 _ _ _)
  · exact measure_mono_null (convexHull_mono hsub) (p25_null_conv3 _ _ _)

theorem MCELL4_LEAF3 (V : Set V3) (ul : List V3) (hp : Packing V) (hs : saturated V)
    (hb : barV V 3 ul) (hn : ¬ nullSet (mcell4 V ul)) :
    leaf V [elV ul 0, elV ul 1, elV ul 3] := by
  by_cases hlt : hl ul < Real.sqrt 2
  · have h4 : ul.length = 4 := hb.1
    have hsw : ∀ i : ℕ, Equiv.swap (2:ℕ) 3 i
        = (if i = 2 then 3 else if i = 3 then 2 else i) := by
      intro i
      by_cases h2 : i = 2
      · subst h2; simp
      · by_cases h3 : i = 3
        · subst h3; simp
        · rw [if_neg h2, if_neg h3]
          exact Equiv.swap_apply_of_ne_of_ne h2 h3
    have hs0 : (Equiv.swap (2:ℕ) 3).symm 0 = 0 := by
      rw [Equiv.symm_apply_eq]; simp [hsw]
    have hs1 : (Equiv.swap (2:ℕ) 3).symm 1 = 1 := by
      rw [Equiv.symm_apply_eq]; simp [hsw]
    have hs2 : (Equiv.swap (2:ℕ) 3).symm 2 = 3 := by
      rw [Equiv.symm_apply_eq]; simp [hsw]
    have hs3 : (Equiv.swap (2:ℕ) 3).symm 3 = 2 := by
      rw [Equiv.symm_apply_eq]; simp [hsw]
    have hwl : leftActionList (Equiv.swap (2:ℕ) 3) ul
        = [elV ul 0, elV ul 1, elV ul 3, elV ul 2] := by
      unfold leftActionList
      rw [h4, show List.range 4 = [0, 1, 2, 3] from by decide]
      show [ul.getD ((Equiv.swap (2:ℕ) 3).symm 0) default,
            ul.getD ((Equiv.swap (2:ℕ) 3).symm 1) default,
            ul.getD ((Equiv.swap (2:ℕ) 3).symm 2) default,
            ul.getD ((Equiv.swap (2:ℕ) 3).symm 3) default]
          = [elV ul 0, elV ul 1, elV ul 3, elV ul 2]
      rw [hs0, hs1, hs2, hs3]
      rfl
    have hperm : permutes (Equiv.swap (2:ℕ) 3) (Set.Icc 0 3) := by
      intro x
      simp only [Set.mem_Icc]
      have hx3 : Equiv.swap (2:ℕ) 3 x ≤ 3 ↔ x ≤ 3 := by
        rw [hsw x]
        split
        · omega
        · split
          · omega
          · omega
      constructor
      · intro hc; exact ⟨by omega, hx3.mpr hc.2⟩
      · intro hc; exact ⟨by omega, hx3.mp hc.2⟩
    have hfix : ∀ j, 4 ≤ j → Equiv.swap (2:ℕ) 3 j = j := by
      intro j hj
      rw [hsw j]
      split
      · omega
      · split
        · omega
        · rfl
    have hbP : barV V 3 (leftActionList (Equiv.swap (2:ℕ) 3) ul) :=
      YIFVQDV_1 V ul 3 (Equiv.swap (2:ℕ) 3) hp hb hlt hperm
    have hmc : mcell 4 V (leftActionList (Equiv.swap (2:ℕ) 3) ul)
        = mcell 4 V ul := RVFXZBU_p14 (i := 4) (by simp) hs hp hb hperm hfix
    have hn4 : ¬ nullSet (mcell4 V (leftActionList (Equiv.swap (2:ℕ) 3) ul)) := by
      rw [show mcell4 V (leftActionList (Equiv.swap (2:ℕ) 3) ul)
            = mcell 4 V (leftActionList (Equiv.swap (2:ℕ) 3) ul) from rfl,
          hmc, show mcell 4 V ul = mcell4 V ul from rfl]
      exact hn
    have hleaf := MCELL4_LEAF2 V (leftActionList (Equiv.swap (2:ℕ) 3) ul) hp hs hbP hn4
    rw [hwl] at hleaf
    exact hleaf
  · exfalso
    have heq : mcell4 V ul = ∅ := by unfold mcell4; rw [if_neg hlt]
    rw [heq] at hn
    exact absurd measure_empty hn

private theorem p25m_list4_eq (ul : List V3) (h : ul.length = 4) :
    ul = [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0, ul.getD 3 0] := by
  cases ul with
  | nil => simp at h
  | cons a t1 =>
    cases t1 with
    | nil => simp at h
    | cons b t2 =>
      cases t2 with
      | nil => simp at h
      | cons c t3 =>
        cases t3 with
        | nil => simp at h
        | cons d t4 =>
          cases t4 with
          | nil => rfl
          | cons _ _ => exact absurd h (by simp)

private theorem p25m_ncard4_ne {x y z w : V3}
    (h : Set.ncard ({x, y, z, w} : Set V3) = 4) : x ≠ y := by
  intro he
  rw [he] at h
  have hsub : ({y, y, z, w} : Set V3) ⊆ ({y, z, w} : Set V3) := by
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
    tauto
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h3 : Set.ncard ({y, z, w} : Set V3) ≤ 3 := by
    have e1 := Set.ncard_insert_le y ({z, w} : Set V3)
    have e2 := Set.ncard_insert_le z ({w} : Set V3)
    have e3 : Set.ncard ({w} : Set V3) = 1 := Set.ncard_singleton w
    omega
  omega

theorem p25m_card4_ne {a b c d : V3}
    (h : Set.ncard ({a, b, c, d} : Set V3) = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have peq : ∀ (p q r s : V3), ({p, q, r, s} : Set V3) = ({a, b, c, d} : Set V3) →
      Set.ncard ({p, q, r, s} : Set V3) = 4 := by
    intro p q r s he
    rw [he]
    exact h
  refine ⟨p25m_ncard4_ne (peq a b c d rfl), p25m_ncard4_ne (peq a c b d ?_),
    p25m_ncard4_ne (peq a d b c ?_), p25m_ncard4_ne (peq b c a d ?_),
    p25m_ncard4_ne (peq b d a c ?_), p25m_ncard4_ne (peq c d a b ?_)⟩
  repeat' ext q
  repeat' simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  all_goals tauto

theorem MCELL4_LEAF_S_LEAF (V : Set V3) (ul : List V3) (u : V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) (hn : ¬ nullSet (mcell4 V ul))
    (hl' : leaf V [elV ul 0, elV ul 1, u]) (hu : u ∈ ({elV ul 2, elV ul 3} : Set V3)) :
    u ∈ s_leaf V [elV ul 0, elV ul 1] := by

  have hne' : mcell4 V ul ≠ ∅ := by
    intro h0
    apply hn
    rw [h0]
    exact measure_empty
  have h4 : ul.length = 4 := hb.1
  have hul4 := p25m_list4_eq ul h4
  have htr : setOfList (truncateSimplex 3 ul)
      = ({elV ul 0, elV ul 1, elV ul 2, elV ul 3} : Set V3) := by
    conv_lhs => rw [hul4]
    rw [TRUNCATE_SIMPLEX_EXPLICIT_3 (ul.getD 0 0) (ul.getD 1 0) (ul.getD 2 0)
      (ul.getD 3 0)]
    ext q
    simp only [setOfList, elV, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hVX : VX V (mcell4 V ul) = setOfList (truncateSimplex 3 ul) := by
    have h1 : VX V (mcell4 V ul) = V ∩ mcell4 V ul :=
      HDTFNFZ (v := elV ul 0) (k := 4) hs hp hb rfl hn
    rw [h1, show mcell4 V ul = mcell 4 V ul from rfl,
      LEPJBDJ V ul 4 hs hp hb (by omega) (by omega) hne']
  have hVX4 : ∀ z : V3, z ∈ VX V (mcell4 V ul) ↔
      z ∈ ({elV ul 0, elV ul 1, elV ul 2, elV ul 3} : Set V3) := by
    intro z
    rw [hVX, htr]
  have hdd := p25m_card4_ne (MCELL4_CARD4 V ul hp hs hb hn)

  obtain ⟨e0, e1, e2⟩ := EL_CC_UH (V := V) (ul := [elV ul 0, elV ul 1, u]) hp hs hl'
  have hedge : ({(ccUh V [elV ul 0, elV ul 1, u]).getD 0 0,
      (ccUh V [elV ul 0, elV ul 1, u]).getD 1 0} : Set V3) ∈ edgeX V (mcell4 V ul) := by
    rw [e0, e1]
    exact ⟨elV ul 0, elV ul 1, rfl, (hVX4 _).mpr (by simp), (hVX4 _).mpr (by simp), hdd.1⟩
  have h4m : mcell4 V ul = mcell 4 V ul := by simp [mcell]
  have hX : mcell4 V ul ∈ mcellSet V := ⟨4, ul, h4m, hb⟩
  have hA : mcell4 V ul ∩ ccA0 [elV ul 0, elV ul 1, u] ≠ ∅ := by
    refine Set.nonempty_iff_ne_empty.mp ⟨u, Set.mem_inter ?_ ?_⟩
    · rw [MCELL4_CONVEX_HULL V ul hp hs hb hn]
      refine subset_convexHull ℝ _ ?_
      rcases Set.mem_insert_iff.mp hu with hx | hx
      · exact Or.inr (Or.inr (Or.inl hx))
      · rw [Set.mem_singleton_iff] at hx
        exact Or.inr (Or.inr (Or.inr hx))
    · unfold ccA0
      have hU := U2_IN_AFF_GT (V := V) (ul := [elV ul 0, elV ul 1, u]) hp hs hl'
      rw [e0, e1, e2] at hU
      exact hU
  by_cases hEq : mcell4 V ul = ccCell V [elV ul 0, elV ul 1, u]
  ·
    refine Set.mem_setOf_eq.mpr ⟨hl', Or.inl ?_⟩
    unfold ccCell at hEq
    obtain ⟨hij, -⟩ := AJRIPQN V ul (ccUh V [elV ul 0, elV ul 1, u]) 4
      (ccKe V [elV ul 0, elV ul 1, u]) hs hp hb
      ((Classical.choose_spec (cc_uh_exists V [elV ul 0, elV ul 1, u]) hp hs
        hl').1)
      (by simp)
      (by rcases CC_KE_34 V [elV ul 0, elV ul 1, u] with h | h <;> simp [h])
      (by
        intro hcon
        have hI : mcell 4 V ul ∩ mcell (ccKe V [elV ul 0, elV ul 1, u])
              V (ccUh V [elV ul 0, elV ul 1, u]) = mcell4 V ul := by
          rw [← h4m, ← hEq, Set.inter_self]
        rw [hI] at hcon
        exact hn hcon)
    exact hij.symm
  ·

    have hEq' : mcell4 V ul = ccCell V [elV ul 1, elV ul 0, u] := by
      have hEq0 := CFFONNL (V := V) (ul := [elV ul 0, elV ul 1, u])
        (X := mcell4 V ul) hp hs hl' hX hedge hA hEq
      rw [e1, e0, e2] at hEq0
      exact hEq0
    refine Set.mem_setOf_eq.mpr ⟨hl', Or.inr ?_⟩
    unfold ccCell at hEq'
    obtain ⟨hij, -⟩ := AJRIPQN V ul (ccUh V [elV ul 1, elV ul 0, u]) 4
      (ccKe V [elV ul 1, elV ul 0, u]) hs hp hb
      ((Classical.choose_spec (cc_uh_exists V [elV ul 1, elV ul 0, u]) hp hs
        (ZASUVOR hp hs hl').1).1)
      (by simp)
      (by rcases CC_KE_34 V [elV ul 1, elV ul 0, u] with h | h <;> simp [h])
      (by
        intro hcon
        have hI : mcell 4 V ul ∩ mcell (ccKe V [elV ul 1, elV ul 0, u])
              V (ccUh V [elV ul 1, elV ul 0, u]) = mcell4 V ul := by
          rw [← h4m, ← hEq', Set.inter_self]
        rw [hI] at hcon
        exact hn hcon)
    exact hij.symm

theorem S_LEAF_CARD2 (V : Set V3) (ul : List V3) (hp : Packing V) (hs : saturated V)
    (hb : barV V 3 ul) (hn : ¬ nullSet (mcell4 V ul)) :
    2 ≤ Set.ncard (s_leaf V [elV ul 0, elV ul 1]) := by
  have h4 := MCELL4_CARD4 V ul hp hs hb hn
  have h23 : (elV ul 2 : V3) ≠ elV ul 3 := by
    intro he
    rw [show ({elV ul 0, elV ul 1, elV ul 2, elV ul 3} : Set V3)
          = ({elV ul 0, elV ul 1, elV ul 2} : Set V3) from by
      ext q
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [he]
      tauto] at h4
    have hle : Set.ncard ({elV ul 0, elV ul 1, elV ul 2} : Set V3) ≤ 3 := by
      have e1 := Set.ncard_insert_le (elV ul 0) ({elV ul 1, elV ul 2} : Set V3)
      have e2 := Set.ncard_insert_le (elV ul 1) ({elV ul 2} : Set V3)
      have e3 : Set.ncard ({elV ul 2} : Set V3) = 1 := Set.ncard_singleton _
      omega
    omega
  have hsub : ({elV ul 2, elV ul 3} : Set V3) ⊆ s_leaf V [elV ul 0, elV ul 1] := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with hx' | hx'
    · subst hx'
      exact MCELL4_LEAF_S_LEAF V ul (elV ul 2) hp hs hb hn (MCELL4_LEAF2 V ul hp hs hb hn)
        (by simp)
    · rw [Set.mem_singleton_iff] at hx'
      subst hx'
      exact MCELL4_LEAF_S_LEAF V ul (elV ul 3) hp hs hb hn (MCELL4_LEAF3 V ul hp hs hb hn)
        (by simp)
  refine le_trans ?_ (Set.ncard_le_ncard hsub (S_LEAF_FINITE V [elV ul 0, elV ul 1] hp hs))
  rw [Set.ncard_pair h23]

end Kepler.Text
