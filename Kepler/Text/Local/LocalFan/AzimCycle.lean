module

public import Kepler.Text.Fan.Polytope
public import Kepler.Text.Fan.Fan
public import Kepler.Text.Fan.TopologyFan
public import Kepler.Text.Packing.Voronoi.OmegaList

@[expose] public section

/-!
# Cyclic-Set Azimuth Cycle and Local Fan Definitions (`WRGCVDR.hl` Part 1)

Port of the foundational definitions and cyclic-set `azim_cycle` toolkit from
Flyspeck `local/WRGCVDR.hl`:
* `dartDecEq3`, `orbitF_p3`, `azimCycle_p3`, `ivsAzimCycle_p3`, `hasOrders_p3`,
  `cyclicOn_p3`, `dih2k_p3`, `HYP_p3`, `localFan_p3`, `convexLocalFan_p3`,
  `cyclicSet_p3`, `generic_p3`, `circular_p3`, `lunar_p3`.
* Hypermap plumbing, dart-set basics, orbit order/cardinality lemmas,
  `AZIM_CYCLE_PROPERTIES`, `IDENTIFY_AZIM_CYCLE`, `AZIM_CYCLE_EQ_SIGMA_FAN`,
  `IVS_AZIM_EQ_INVERSE_SIGMA_FAN`, and projection lemmas.
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Set Classical

/-! ## Local instances and plain-function orbit (`orbit_map`) -/

/-- Compatibility alias for the canonical `DecidableEq (V3 × V3)` instance
(`instDecidableEqProd` under `open Classical`), lowered to priority 0 so
typeclass synthesis always resolves to `instDecidableEqProd` without clashing. -/
noncomputable instance (priority := 0) dartDecEq3 : DecidableEq (V3 × V3) :=
  fun a b => instDecidableEqProd a b

/-- HOL `orbit_map f x` (hypermap.hl:49) on a plain function; the
`Equiv.Perm` version is `Kepler.Text.orbitMap`. NEEDS: merge with the
hypermap layer's plain-function `orbit_map` when ported. -/
def orbitF_p3 {α : Type*} (f : α → α) (x : α) : Set α := {y | ∃ n : ℕ, f^[n] x = y}

/-- HOL `azim_cycle` (sphere.hl:414; minimal azimuth, distance tiebreak,
`W SUBSET {p}` degenerate case). NEEDS: upstream home in the sphere/fan_defs
layer; `_p3` copy. Note the argument order of the repo `projection`:
HOL `projection (w-v) (u-v)` ↔ `projection (u - v) (w - v)`. -/
noncomputable def azimCycle_p3 (W : Set V3) (v w p : V3) : V3 :=
  if W ⊆ {p} then p
  else
    Classical.epsilon fun u : V3 => u ≠ p ∧ u ∈ W ∧ ∀ q ∈ W, q ≠ p →
      azim v w p u < azim v w p q ∨
        azim v w p u = azim v w p q ∧
          ‖projection (u - v) (w - v)‖ ≤ ‖projection (q - v) (w - v)‖

/-! ## Definitions (WRGCVDR.hl:78–172, 341, 2773–2914) -/

/-- HOL `has_orders` (WRGCVDR.hl:78; also localization.hl:20 — `_p3`). -/
def hasOrders_p3 {α : Type*} (f : α → α) (k : ℕ) : Prop :=
  (∀ i, 0 < i → i < k → ¬(f^[i] = id)) ∧ f^[k] = id

/-- HOL `cyclic_on` (WRGCVDR.hl:82; also localization.hl:27 — `_p3`). -/
def cyclicOn_p3 {α : Type*} (f : α → α) (S : Set α) : Prop :=
  ∀ x ∈ S, S = {z | ∃ n : ℕ, z = f^[n] x}

/-- HOL `dih2k` (WRGCVDR.hl:86; also localization.hl:30 — `_p3`), with the
`Hypermap` structure carrying `dart`/maps (finiteness built in). -/
def dih2k_p3 {α : Type*} [DecidableEq α] (H : Hypermap α) (k : ℕ) : Prop :=
  H.darts.card = 2 * k ∧
    (∀ x ∈ H.darts, (↑H.darts : Set α) = H.face x ∪ (H.nodeMap : α → α) '' H.face x) ∧
    hasOrders_p3 (H.faceMap : α → α) k ∧
    hasOrders_p3 (H.edgeMap : α → α) 2 ∧
    hasOrders_p3 (H.nodeMap : α → α) 2

/-- HOL `EE` (WRGCVDR.hl:95; also localization.hl:38 — `_p3`). -/
def EE_p3 {α : Type*} (v : α) (S : Set (Set α)) : Set α := {w | {v, w} ∈ S}

/-- HOL `ord_pairs` (WRGCVDR.hl:97; also localization.hl:40 — `_p3`). -/
def ordPairs_p3 {α : Type*} (E : Set (Set α)) : Set (α × α) := {p | {p.1, p.2} ∈ E}

/-- HOL `self_pairs` (WRGCVDR.hl:99; also localization.hl:42 — `_p3`). -/
def selfPairs_p3 {α : Type*} (E : Set (Set α)) (V : Set α) : Set (α × α) :=
  {p | p.1 = p.2 ∧ p.1 ∈ V ∧ EE_p3 p.1 E = ∅}

/-- HOL `darts_of_hyp` (WRGCVDR.hl:102; also localization.hl:45 — `_p3`). -/
def dartsOfHyp_p3 {α : Type*} (E : Set (Set α)) (V : Set α) : Set (α × α) :=
  ordPairs_p3 E ∪ selfPairs_p3 E V

/-- HOL `ee_of_hyp` (WRGCVDR.hl:105; also localization.hl:48 — `_p3`). -/
noncomputable def eeOfHyp_p3 (_x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    V3 × V3 :=
  if d ∈ dartsOfHyp_p3 E V then (d.2, d.1) else d

/-- HOL `nn_of_hyp` (WRGCVDR.hl:113; also localization.hl:51 — `_p3`). -/
noncomputable def nnOfHyp_p3 (x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    V3 × V3 :=
  if d ∈ dartsOfHyp_p3 E V then (d.1, azimCycle_p3 (EE_p3 d.1 E) x d.1 d.2) else d

/-- HOL `ivs_azim_cycle` (WRGCVDR.hl:126; also localization.hl:55, whose
owner is the LocalAuto2 lane — `_p3`). -/
noncomputable def ivsAzimCycle_p3 (W : Set V3) (v0 v w : V3) : V3 :=
  if W = ∅ then w else Classical.epsilon fun x => x ∈ W ∧ azimCycle_p3 W v0 v x = w

/-- HOL `ff_of_hyp` (WRGCVDR.hl:130; also localization.hl:59 — `_p3`). -/
noncomputable def ffOfHyp_p3 (x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    V3 × V3 :=
  if d ∈ dartsOfHyp_p3 E V then (d.2, ivsAzimCycle_p3 (EE_p3 d.2 E) x d.2 d.1) else d

/-- HOL `HYP` (WRGCVDR.hl:140; also localization.hl:63 — `_p3`): the 4-tuple
`(darts, e, n, f)`; the hypermap coercion is rendered by the `∃`-form in
`localFan_p3`/`HYP_LEMMA` (see encoding notes). -/
noncomputable def HYP_p3 (x : V3) (V : Set V3) (E : Set (Set V3)) :
    Set (V3 × V3) × ((V3 × V3 → V3 × V3) × ((V3 × V3 → V3 × V3) × (V3 × V3 → V3 × V3))) :=
  (dartsOfHyp_p3 E V, (eeOfHyp_p3 x V E, (nnOfHyp_p3 x V E, ffOfHyp_p3 x V E)))

/-- HOL `local_fan` (WRGCVDR.hl:144; also localization.hl:66 — `_p3`),
rendered existentially over the `Hypermap` whose components are those of
`HYP_p3 0 V E` (encoding notes). -/
def localFan_p3 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)) : Prop :=
  ∃ H : Hypermap (V3 × V3),
    (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
    (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 0 V E ∧
    (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 0 V E ∧
    (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 0 V E ∧
    FAN 0 V E ∧
    (∃ x ∈ H.darts, FF = H.face x) ∧
    dih2k_p3 H FF.ncard

/-- HOL `azim_in_fan` (WRGCVDR.hl:151; also localization.hl:74 — `_p3`;
compare `Kepler.Text.Fan.azimFan`). -/
noncomputable def azimInFan_p3 (d : V3 × V3) (E : Set (Set V3)) : ℝ :=
  let dd := azimCycle_p3 (EE_p3 d.1 E) 0 d.1 d.2
  if 1 < (EE_p3 d.1 E).ncard then azim 0 d.1 d.2 dd else 2 * Real.pi

/-- HOL `wedge_in_fan_gt` (WRGCVDR.hl:156; also localization.hl:79 — `_p3`). -/
noncomputable def wedgeInFanGt_p3 (d : V3 × V3) (E : Set (Set V3)) : Set V3 :=
  if 1 < (EE_p3 d.1 E).ncard then
    Kepler.Geom.wedge 0 d.1 d.2 (azimCycle_p3 (EE_p3 d.1 E) 0 d.1 d.2)
  else if EE_p3 d.1 E = {d.2} then
    {x | x ∉ affGe ({0, d.1} : Set V3) {d.2}}
  else
    {x | x ∉ affineSpan ℝ ({0, d.1} : Set V3)}

/-- HOL `wedge_ge` (WRGCVDR.hl:162; also localization.hl:85 — `_p3`).
Identical body to `Kepler.Text.wedgeGe` (PackingAuto2); kept as a `_p3`
copy per the lane convention. NEEDS: dedup at merge. -/
def wedgeGe_p3 (v0 v1 w1 w2 : V3) : Set V3 :=
  {z | 0 ≤ azim v0 v1 w1 z ∧ azim v0 v1 w1 z ≤ azim v0 v1 w1 w2}

/-- HOL `wedge_in_fan_ge` (WRGCVDR.hl:165; also localization.hl:88 — `_p3`). -/
noncomputable def wedgeInFanGe_p3 (d : V3 × V3) (E : Set (Set V3)) : Set V3 :=
  if 1 < (EE_p3 d.1 E).ncard then
    wedgeGe_p3 0 d.1 d.2 (azimCycle_p3 (EE_p3 d.1 E) 0 d.1 d.2)
  else univ

/-- HOL `convex_local_fan` (WRGCVDR.hl:169; also localization.hl:92 — `_p3`). -/
def convexLocalFan_p3 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)) : Prop :=
  localFan_p3 V E FF ∧
    ∀ x ∈ FF, azimInFan_p3 x E ≤ Real.pi ∧ V ⊆ wedgeInFanGe_p3 x E

/-- HOL `cyclic_set` (polyhedron.hl:126; needed by IDENTIFY_AZIM_CYCLE and
CYCLIC_SET_IMP_NOT_COLLINEAR). Identical to `Kepler.Text.cyclicSet`
(PolyAuto1). NEEDS: dedup at merge — `_p3` copy. -/
def cyclicSet_p3 (W : Set V3) (v w : V3) : Prop :=
  v ≠ w ∧ W.Finite ∧
    (∀ p ∈ W, ∀ q ∈ W, ∀ h : ℝ, p - q = h • (v - w) → p = q) ∧
    W ∩ affineSpan ℝ ({v, w} : Set V3) = ∅

/-- HOL `permutes` for a plain function (hypermap.hl): maps D into D,
identity off D, injective on D. Used for `ee/nn/ff_of_hyp` permutes
statements (`PermutesOn` covers the `Equiv.Perm` case). -/
def permutesF_p3 {α : Type*} (g : α → α) (D : Set α) : Prop :=
  (∀ d ∈ D, g d ∈ D) ∧ (∀ d ∉ D, g d = d) ∧ ∀ a ∈ D, ∀ b ∈ D, g a = g b → a = b

-- HOL `choose_nd_point` (WRGCVDR.hl:341, `new_specification` from
-- `IN_V_OF_FAN_EXISTS_DART` via SKOLEM) is defined after that theorem below
-- (Lean name-resolution order).

/-- HOL `power_map_points` (fan_chemin.hl; upstream, not ported): the
`n`-fold iterate of `f x V E v` started at `w`. `_p3` copy. -/
def powerMapPoints_p3 (f : V3 → Set V3 → Set (Set V3) → V3 → V3 → V3) (x : V3)
    (V : Set V3) (E : Set (Set V3)) (v w : V3) (n : ℕ) : V3 :=
  (f x V E v)^[n] w

/-- HOL `v_prime` (WRGCVDR.hl:2773; also localization.hl — `_p3`). -/
def vPrime_p3 (V : Set V3) (FF : Set (V3 × V3)) : Set V3 := {v | v ∈ V ∧ ∃ w, (v, w) ∈ FF}

/-- HOL `e_prime` (WRGCVDR.hl:2776; also localization.hl — `_p3`). -/
def ePrime_p3 (E : Set (Set V3)) (FF : Set (V3 × V3)) : Set (Set V3) :=
  {e | ∃ v w, e = {v, w} ∧ {v, w} ∈ E ∧ (v, w) ∈ FF}

/-- HOL `generic` (WRGCVDR.hl:2902, Definition 7.8 RTPRRJS; also
localization.hl — `_p3`). -/
def generic_p3 (V : Set V3) (E : Set (Set V3)) : Prop :=
  ∀ v w u, {v, w} ∈ E → u ∈ V → affGe {0} {v, w} ∩ affLt {0} {u} = ∅

/-- HOL `circular` (WRGCVDR.hl:2907; also localization.hl — `_p3`). -/
def circular_p3 (V : Set V3) (E : Set (Set V3)) : Prop :=
  ∃ v w u, {v, w} ∈ E ∧ u ∈ V ∧ ¬(affGt {0} {v, w} ∩ affLt {0} {u} = ∅)

/-- HOL `lunar` (WRGCVDR.hl:2912; also localization.hl — `_p3`). -/
def lunar_p3 (d : V3 × V3) (V : Set V3) (E : Set (Set V3)) : Prop :=
  ¬circular_p3 V E ∧ {d.1, d.2} ⊆ V ∧ d.1 ≠ d.2 ∧ Collinear3 0 d.1 d.2

/-! ## Hypermap plumbing and iterate basics (WRGCVDR.hl:49–233, 261–271,
347–351, 778–784, 227–232) -/

/-- WRGCVDR.hl:174 `FST_SND_FORM_OF_4_TUPLE`: the 4-tuple is determined by
its iterated projections. -/
theorem FST_SND_FORM_OF_4_TUPLE {α β γ δ : Type*} {X : α × β × γ × δ}
    {D : α} {e : β} {n : γ} {f : δ} :
    (X.1 = D ∧ X.2.1 = e ∧ X.2.2.1 = n ∧ X.2.2.2 = f) ↔ X = (D, e, n, f) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have heta : X = (X.1, X.2.1, X.2.2.1, X.2.2.2) := rfl
    rw [heta, h1, h2, h3, h4]
  · intro h
    rw [h]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- WRGCVDR.hl:49 `SPEC_HY_ELEMS`: the component reading of the
hypermap-carrier tuple (structure encoding absorbs `tuple_hypermap`). -/
theorem SPEC_HY_ELEMS {α : Type*} [DecidableEq α]
    (X : Finset α × Equiv.Perm α × Equiv.Perm α × Equiv.Perm α)
    (D : Finset α) (e n f : Equiv.Perm α) :
    (X.1 = D ∧ X.2.1 = e ∧ X.2.2.1 = n ∧ X.2.2.2 = f) ↔ X = (D, e, n, f) :=
  FST_SND_FORM_OF_4_TUPLE

/-- WRGCVDR.hl:66 `hypermap`: the carrier of a hypermap permutes its darts
and `e∘n∘f = I` (structure fields; HOL derives it from `hypermap_lemma`). -/
theorem HYPERMAP {α : Type*} [DecidableEq α] (H : Hypermap α) :
    PermutesOn H.edgeMap H.darts ∧ PermutesOn H.nodeMap H.darts ∧
      PermutesOn H.faceMap H.darts ∧ H.edgeMap * H.nodeMap * H.faceMap = 1 :=
  H.hypermap_lemma

/-- WRGCVDR.hl:238 (anonymous prove): edges land in `V` under `⋃₀ E ⊆ V`. -/
theorem PAIRS_IN_UNIONS {E : Set (Set V3)} {V : Set V3} {a b : V3}
    (he : {a, b} ∈ E) (hsub : ⋃₀ E ⊆ V) : a ∈ V ∧ b ∈ V :=
  ⟨hsub (show a ∈ ⋃₀ E from ⟨{a, b}, he, Set.mem_insert a {b}⟩),
    hsub (show b ∈ ⋃₀ E from
      ⟨{a, b}, he, Set.mem_insert_of_mem a (Set.mem_singleton b)⟩)⟩

/-- WRGCVDR.hl:245 `IN_DARTS_HYP_IMP_FST_SND_IN_V`. -/
theorem IN_DARTS_HYP_IMP_FST_SND_IN_V {E : Set (Set V3)} {V : Set V3}
    (hsub : ⋃₀ E ⊆ V) {y : V3 × V3} (hy : y ∈ dartsOfHyp_p3 E V) :
    y.1 ∈ V ∧ y.2 ∈ V := by
  rcases (Set.mem_union _ _ _).mp hy with h | h
  · exact PAIRS_IN_UNIONS h hsub
  · exact ⟨h.2.1, by rw [← h.1]; exact h.2.1⟩

/-- WRGCVDR.hl:187 `V_IN_DARTS_IMP_SWICH_SO_DO`. -/
theorem V_IN_DARTS_IMP_SWICH_SO_DO {α : Type*} {E : Set (Set α)} {V : Set α}
    {v : α × α} (h : v ∈ dartsOfHyp_p3 E V) : (v.2, v.1) ∈ dartsOfHyp_p3 E V := by
  rcases (Set.mem_union _ _ _).mp h with h | h
  · refine Set.mem_union_left _ ?_
    have h' : {v.1, v.2} ∈ E := h
    rw [Set.pair_comm] at h'
    exact h'
  · have h' : v.1 = v.2 ∧ v.1 ∈ V ∧ EE_p3 v.1 E = ∅ := h
    refine Set.mem_union_right _ ?_
    show v.2 = v.1 ∧ v.2 ∈ V ∧ EE_p3 v.2 E = ∅
    exact ⟨h'.1.symm, by rw [← h'.1]; exact h'.2.1, by rw [← h'.1]; exact h'.2.2⟩

/-- WRGCVDR.hl:198 `V_IN_DARTS_IFF_SWICH_SO_DO` (HOL takes the implication
as the iff). -/
theorem V_IN_DARTS_IFF_SWICH_SO_DO {α : Type*} {E : Set (Set α)} {V : Set α}
    {v : α × α} : v ∈ dartsOfHyp_p3 E V ↔ (v.2, v.1) ∈ dartsOfHyp_p3 E V :=
  ⟨V_IN_DARTS_IMP_SWICH_SO_DO, V_IN_DARTS_IMP_SWICH_SO_DO⟩

/-- WRGCVDR.hl:261 `POWER_SND`; HOL `POWER`/`ITER` both collapse to
`Nat.iterate`. -/
theorem POWER_SND {α : Type*} (f : α → α) (n : ℕ) : f^[n + 1] = f ∘ f^[n] :=
  Function.iterate_succ' f n

/-- WRGCVDR.hl:268 `POWER_TO_ITER`: definitional in the Lean encoding. -/
theorem POWER_TO_ITER {α : Type*} (f : α → α) (n : ℕ) :
    (f^[n] : α → α) = fun x => f^[n] x := rfl

/-- WRGCVDR.hl:347 `ITER_N_I`. -/
theorem ITER_N_I {α : Type*} (n : ℕ) : (id : α → α)^[n] = id := Function.iterate_id n

/-- WRGCVDR.hl:633 `ITER1`. -/
theorem ITER1 {α : Type*} (f : α → α) : f^[1] = f := Function.iterate_one f

/-- WRGCVDR.hl:227 `X_IN_ITS_ORBIT`. -/
theorem X_IN_ITS_ORBIT {α : Type*} (f : α → α) (x : α) : x ∈ orbitF_p3 f x :=
  ⟨0, rfl⟩

/-- WRGCVDR.hl:231 `X_IN_HYP_ORBITS`. -/
theorem X_IN_HYP_ORBITS {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    x ∈ H.edge x ∧ x ∈ H.node x ∧ x ∈ H.face x :=
  ⟨H.mem_edge_self x, H.mem_node_self x, H.mem_face_self x⟩

/-- WRGCVDR.hl:778 `IN_ORBIT_MAP_IMP_F_Y`. -/
theorem IN_ORBIT_MAP_IMP_F_Y {α : Type*} {f : α → α} {x y : α}
    (h : y ∈ orbitF_p3 f x) : f y ∈ orbitF_p3 f x := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n + 1, by rw [Function.iterate_succ_apply', hn]⟩

/-! ## Darts-set basics (WRGCVDR.hl:275–342, 1294–1297, 1347–1588,
1802–1804, 2857–2863) -/

/-- WRGCVDR.hl:290 `IN_ORD_PAIRS_IMP_IMP_IN_TOO`. -/
theorem IN_ORD_PAIRS_IMP_IMP_IN_TOO {α : Type*} {E : Set (Set α)} {V : Set α}
    {y : α × α} {d : α} (hy : y ∈ ordPairs_p3 E)
    (hd : (y.1, d) ∈ dartsOfHyp_p3 E V) : (y.1, d) ∈ ordPairs_p3 E := by
  rcases (Set.mem_union _ _ _).mp hd with h | h
  · exact h
  · exfalso
    have hself : y.1 = d ∧ y.1 ∈ V ∧ EE_p3 y.1 E = ∅ := h
    have hyE : y.2 ∈ EE_p3 y.1 E := hy
    exact absurd hyE (by rw [hself.2.2]; exact fun hc => hc)

/-- WRGCVDR.hl:313 `IN_ORD_PAIRS_IMP_SND_IN_EE_FST`. -/
theorem IN_ORD_PAIRS_IMP_SND_IN_EE_FST {α : Type*} {E : Set (Set α)}
    {y : α × α} (hy : y ∈ ordPairs_p3 E) : y.2 ∈ EE_p3 y.1 E := hy

/-- WRGCVDR.hl:1294 `IN_SELF_PAIRS_IMP_EE_EMPTY`. -/
theorem IN_SELF_PAIRS_IMP_EE_EMPTY {α : Type*} {E : Set (Set α)} {V : Set α}
    {x : α × α} (h : x ∈ selfPairs_p3 E V) : EE_p3 x.1 E = ∅ := h.2.2

/-- WRGCVDR.hl:327 `IN_SELF_PAIRS_IMP_FST_EQ_SND_FORALL`. -/
theorem IN_SELF_PAIRS_IMP_FST_EQ_SND_FORALL {α : Type*} {E : Set (Set α)} {V : Set α}
    (v : α) {y : α × α} (hy : y ∈ selfPairs_p3 E V)
    (hd : (y.1, v) ∈ dartsOfHyp_p3 E V) : y.1 = v := by
  rcases (Set.mem_union _ _ _).mp hd with h | h
  · exfalso
    have hv : v ∈ EE_p3 y.1 E := h
    exact absurd hv (by rw [hy.2.2]; exact fun hc => hc)
  · exact h.1

/-- WRGCVDR.hl:1347 `IN_E_IMP_IMP_IN_DARTS`. -/
theorem IN_E_IMP_IMP_IN_DARTS {α : Type*} {E : Set (Set α)} {V : Set α} {a b : α}
    (h : {a, b} ∈ E) : (a, b) ∈ dartsOfHyp_p3 E V := Set.mem_union_left _ h

/-- WRGCVDR.hl:1358 `PAIR_EQ2`. -/
theorem PAIR_EQ2 {α β : Type*} {a b : α × β} : a = b ↔ a.1 = b.1 ∧ a.2 = b.2 := by
  constructor
  · intro h; rw [h]; exact ⟨rfl, rfl⟩
  · intro h
    cases a with
    | mk a1 a2 =>
      cases b with
      | mk b1 b2 =>
        simp only at h
        rw [h.1, h.2]

/-- WRGCVDR.hl:1363 `IN_ORD_E_EQ_IN_E`. -/
theorem IN_ORD_E_EQ_IN_E {α : Type*} {E : Set (Set α)} (x : α × α) :
    x ∈ ordPairs_p3 E ↔ {x.1, x.2} ∈ E := Iff.rfl

/-- WRGCVDR.hl:1568 `IN_E_IFF_IN_ORD_E`. -/
theorem IN_E_IFF_IN_ORD_E {α : Type*} {E : Set (Set α)} (a b : α) :
    {a, b} ∈ E ↔ (a, b) ∈ ordPairs_p3 E := Iff.rfl

/-- WRGCVDR.hl:1576 `IN_ORD_E_IFF_SWITCH_TOO`. -/
theorem IN_ORD_E_IFF_SWITCH_TOO {α : Type*} {E : Set (Set α)} (x : α × α) :
    x ∈ ordPairs_p3 E ↔ (x.2, x.1) ∈ ordPairs_p3 E := by
  rw [IN_ORD_E_EQ_IN_E, IN_ORD_E_EQ_IN_E]
  exact ⟨fun h => Set.pair_comm x.1 x.2 ▸ h, fun h => Set.pair_comm x.2 x.1 ▸ h⟩

/-- WRGCVDR.hl:275 `UNI_E_IMP_EE_EQ_SET_OF_EDGE`. -/
theorem UNI_E_IMP_EE_EQ_SET_OF_EDGE {E : Set (Set V3)} {V : Set V3}
    (h : ⋃₀ E ⊆ V) (v : V3) : EE_p3 v E = setOfEdge v V E := by
  ext w
  constructor
  · intro hw
    have hwV : w ∈ ⋃₀ E := Set.mem_sUnion.mpr ⟨{v, w}, hw, by simp⟩
    exact ⟨hw, h hwV⟩
  · rintro ⟨hw, -⟩
    exact hw

/-- WRGCVDR.hl:1264 `EE_SUBSET_UNIONS_E`. -/
theorem EE_SUBSET_UNIONS_E {α : Type*} (v : α) (E : Set (Set α)) :
    EE_p3 v E ⊆ ⋃₀ E := fun w hw => Set.mem_sUnion.mpr ⟨{v, w}, hw, by simp⟩

/-- WRGCVDR.hl:2861 `SUBSET_IMP_SO_DO_EE`. -/
theorem SUBSET_IMP_SO_DO_EE {α : Type*} {W1 W2 : Set (Set α)} (h : W1 ⊆ W2) (v : α) :
    EE_p3 v W1 ⊆ EE_p3 v W2 := fun _ hw => h hw

/-- WRGCVDR.hl:203 `IN_V_OF_FAN_EXISTS_DART`. -/
theorem IN_V_OF_FAN_EXISTS_DART {E : Set (Set V3)} {V : Set V3} (hsub : ⋃₀ E ⊆ V)
    {u : V3} (hu : u ∈ V) : ∃ v ∈ V, (u, v) ∈ dartsOfHyp_p3 E V := by
  by_cases hex : ∃ w, {u, w} ∈ E
  · obtain ⟨w, hw⟩ := hex
    have hwV : w ∈ ⋃₀ E := Set.mem_sUnion.mpr ⟨{u, w}, hw, by simp⟩
    exact ⟨w, hsub hwV, Set.mem_union_left _ hw⟩
  · have hE : EE_p3 u E = ∅ := by
      rw [EE_p3]
      exact Set.eq_empty_iff_forall_notMem.mpr fun w hw => hex ⟨w, hw⟩
    exact ⟨u, hu, Set.mem_union_right _ ⟨rfl, hu, hE⟩⟩

-- HOL `choose_nd_point` (WRGCVDR.hl:341): Skolemization of the previous.

/-- HOL `choose_nd_point` (WRGCVDR.hl:341, `new_specification` from
`IN_V_OF_FAN_EXISTS_DART` via SKOLEM). -/
noncomputable def chooseNdPoint_p3 (u : V3) (E : Set (Set V3)) (V : Set V3) : V3 :=
  if h : ⋃₀ E ⊆ V ∧ u ∈ V then Classical.choose (IN_V_OF_FAN_EXISTS_DART h.1 h.2) else u

/-- WRGCVDR.hl:341 `choose_nd_point` (the specification). -/
theorem choose_nd_point (u : V3) (E : Set (Set V3)) (V : Set V3) (h1 : ⋃₀ E ⊆ V)
    (h2 : u ∈ V) :
    chooseNdPoint_p3 u E V ∈ V ∧ (u, chooseNdPoint_p3 u E V) ∈ dartsOfHyp_p3 E V := by
  have hexp : chooseNdPoint_p3 u E V = Classical.choose (IN_V_OF_FAN_EXISTS_DART h1 h2) :=
    dif_pos ⟨h1, h2⟩
  rw [hexp]
  exact Classical.choose_spec (IN_V_OF_FAN_EXISTS_DART h1 h2)

/-! ## Order/cardinality lemmas (WRGCVDR.hl:357–586, 744–791,
2503–2504, 2868–2888) -/

/-- WRGCVDR.hl:357 `HAS_ORDERS_IMP_ORBIT_MAP_FIRST_ROW`. -/
theorem HAS_ORDERS_IMP_ORBIT_MAP_FIRST_ROW {α : Type*} {f : α → α} {k : ℕ}
    (hf : hasOrders_p3 f k) (hk : k ≠ 0) (x : α) :
    orbitF_p3 f x = {y | ∃ n < k, f^[n] x = y} := by
  have hid := hf.2
  have key : ∀ n : ℕ, f^[n] x = f^[n % k] x := by
    intro n
    have hnm : n = k * (n / k) + n % k := (Nat.div_add_mod n k).symm
    conv => lhs; rw [hnm]
    rw [Function.iterate_add, Function.iterate_mul, hid]
    simp
  ext y
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n % k, Nat.mod_lt n (Nat.pos_of_ne_zero hk), (key n).symm⟩
  · rintro ⟨n, -, rfl⟩
    exact ⟨n, rfl⟩

/-- WRGCVDR.hl:469 `FINITENESS_OF_K_FIRST_ELMS` (stated early for reuse;
HOL places it at line 469). -/
theorem FINITENESS_OF_K_FIRST_ELMS {α : Type*} (f : ℕ → α) (k : ℕ) :
    (f '' {n : ℕ | n < k}).Finite :=
  (Set.finite_Iio k).image f

/-- WRGCVDR.hl:381 `FINITE_OF_N_FIRST_ELMS`. -/
theorem FINITE_OF_N_FIRST_ELMS {α : Type*} (f : α → α) (k : ℕ) (x : α) :
    {y : α | ∃ n < k, f^[n] x = y}.Finite := by
  have hsub : {y : α | ∃ n < k, f^[n] x = y} ⊆ (fun n => f^[n] x) '' {n : ℕ | n < k} :=
    fun y hy => hy
  exact ((FINITENESS_OF_K_FIRST_ELMS (fun n => f^[n] x) k).subset hsub)

/-- WRGCVDR.hl:396 `CARD_INSERT_GE_AND_LE`. -/
theorem CARD_INSERT_GE_AND_LE {α : Type*} (s : Finset α) (x : α) :
    s.card ≤ (insert x s).card ∧ (insert x s).card ≤ s.card + 1 :=
  ⟨Finset.card_le_card (Finset.subset_insert _ _), Finset.card_insert_le x s⟩

/-- WRGCVDR.hl:408 `HAVING_ORDERS_K_IMP_CARD_ORBIT_LE_K`. -/
theorem HAVING_ORDERS_K_IMP_CARD_ORBIT_LE_K {α : Type*} {f : α → α} {k : ℕ}
    (hf : hasOrders_p3 f k) (hk : k ≠ 0) (x : α) : (orbitF_p3 f x).ncard ≤ k := by
  have hEq : {y : α | ∃ n < k, f^[n] x = y} = (fun n => f^[n] x) '' (Finset.range k : Set ℕ) := by
    ext y
    simp [Finset.mem_range]
  rw [HAS_ORDERS_IMP_ORBIT_MAP_FIRST_ROW hf hk x, hEq]
  calc Set.ncard ((fun n => f^[n] x) '' (Finset.range k : Set ℕ))
      ≤ Set.ncard (Finset.range k : Set ℕ) := Set.ncard_image_le
    _ = k := by rw [Set.ncard_coe_finset, Finset.card_range]

/-- WRGCVDR.hl:479 `CARD_K_FIRST_ELMS_LE_K`. -/
theorem CARD_K_FIRST_ELMS_LE_K {α : Type*} (f : ℕ → α) (k : ℕ) :
    Set.ncard (f '' {n : ℕ | n < k}) ≤ k := by
  have hEq : (f '' {n : ℕ | n < k}) = f '' (Finset.range k : Set ℕ) := by
    ext y
    simp [Finset.mem_range]
  rw [hEq]
  calc Set.ncard (f '' (Finset.range k : Set ℕ))
      ≤ Set.ncard (Finset.range k : Set ℕ) := Set.ncard_image_le
    _ = k := by rw [Set.ncard_coe_finset, Finset.card_range]

/-- WRGCVDR.hl:434 `CARD_LE_K_OF_SET_K_FIRST_ELMS` (HOL derives it from
`CARD_FINITE_SERIES_LE`; identical content to `CARD_K_FIRST_ELMS_LE_K`). -/
theorem CARD_LE_K_OF_SET_K_FIRST_ELMS {α : Type*} (f : ℕ → α) (k : ℕ) :
    Set.ncard (f '' {n : ℕ | n < k}) ≤ k :=
  CARD_K_FIRST_ELMS_LE_K f k

/-- WRGCVDR.hl:528 `CARD_K_ELMS_EQ_K_IMP_ALL_DISTINCT`. -/
theorem CARD_K_ELMS_EQ_K_IMP_ALL_DISTINCT {α : Type*} [DecidableEq α] (f : ℕ → α)
    (k : ℕ) (h : Set.ncard (f '' {n : ℕ | n < k}) = k) :
    ∀ i j, i < k → j < k → i ≠ j → f i ≠ f j := by
  have hEq : (f '' {n : ℕ | n < k}) = f '' (Finset.range k : Set ℕ) := by
    ext y; simp
  rw [hEq] at h
  have h2 : (Finset.image f (Finset.range k)).card = (Finset.range k).card := by
    rw [← Set.ncard_coe_finset (Finset.image f (Finset.range k)), Finset.coe_image, h,
      Finset.card_range]
  have hinj : Set.InjOn f ((Finset.range k : Finset ℕ) : Set ℕ) :=
    Finset.card_image_iff.mp h2
  intro i j hi hj hij hfe
  exact hij (hinj (by simpa using hi) (by simpa using hj) hfe)

/-- WRGCVDR.hl:575 `CARD_ITER_K_EK_IMP_DIST`. -/
theorem CARD_ITER_K_EK_IMP_DIST {α : Type*} [DecidableEq α] (f : α → α) (x : α) (k : ℕ)
    (h : Set.ncard ((fun n => f^[n] x) '' {n : ℕ | n < k}) = k) :
    ∀ i j, i < k → j < k → i ≠ j → f^[i] x ≠ f^[j] x :=
  CARD_K_ELMS_EQ_K_IMP_ALL_DISTINCT (fun n => f^[n] x) k h

/-- WRGCVDR.hl:546 `CARD_UNION_NOT_DISTJ_LT`. -/
theorem CARD_UNION_NOT_DISTJ_LT {α : Type*} {s t : Set α} (hs : s.Finite) (ht : t.Finite)
    (h : s ∩ t ≠ ∅) : (s ∪ t).ncard < s.ncard + t.ncard :=
  Set.ncard_union_lt hs ht fun hd => h (by rwa [Set.disjoint_iff_inter_eq_empty] at hd)

/-- WRGCVDR.hl:683 `HAS_ORDK_IN_ORBIT_IMP_SAME_ORBIT`. -/
theorem HAS_ORDK_IN_ORBIT_IMP_SAME_ORBIT {α : Type*} {f : α → α} {k : ℕ}
    (hf : hasOrders_p3 f k) (hk : k ≠ 0) {x y : α} (h : x ∈ orbitF_p3 f y) :
    orbitF_p3 f x = orbitF_p3 f y := by
  obtain ⟨n, rfl⟩ := h
  have key : ∀ m : ℕ, f^[m] y = f^[m % k] y := by
    intro m
    have hnm : m = k * (m / k) + m % k := (Nat.div_add_mod m k).symm
    conv => lhs; rw [hnm]
    rw [Function.iterate_add, Function.iterate_mul, hf.2]
    simp
  have main : ∀ q < k, orbitF_p3 f (f^[q] y) = orbitF_p3 f y := by
    intro q hq
    ext z
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨m + q, Function.iterate_add_apply f m q y⟩
    · rintro ⟨m, rfl⟩
      have hEq2 : k - q + q = k := by omega
      have hy : f^[k - q] (f^[q] y) = y := by
        rw [← Function.iterate_add_apply, hEq2, hf.2]
        simp
      exact ⟨m + (k - q), by rw [Function.iterate_add_apply, hy]⟩
  have hnx : orbitF_p3 f (f^[n] y) = orbitF_p3 f (f^[n % k] y) := by congr 1; exact key n
  rw [hnx, main (n % k) (Nat.mod_lt n (Nat.pos_of_ne_zero hk))]

/-- WRGCVDR.hl:744 `TOW_BIJS_IMP_BIJ_BETWEEN_FIRST` (the HOL choice
`@a. a IN S2 /\ f x = g a` rendered by a `dite` on the existence, since
Lean's `Classical.epsilon` needs `Nonempty`). -/
theorem TOW_BIJS_IMP_BIJ_BETWEEN_FIRST {α β γ : Type*} {f : β → α} {g : γ → α}
    {S1 : Set β} {S2 : Set γ} {V : Set α}
    {aa : γ} (hf : Set.BijOn f S1 V) (hg : Set.BijOn g S2 V) (ff : β → γ)
    (hff : ∀ x, ff x = if h : ∃ a : γ, a ∈ S2 ∧ f x = g a then h.choose else aa) :
    Set.BijOn ff S1 S2 := by
  have hkey : ∀ x ∈ S1, ff x ∈ S2 ∧ f x = g (ff x) := by
    intro x hx
    obtain ⟨a, ha2, hga⟩ := hg.surjOn (hf.mapsTo hx)
    have hex : ∃ a : γ, a ∈ S2 ∧ f x = g a := ⟨a, ha2, hga.symm⟩
    rw [hff x, dif_pos hex]
    exact hex.choose_spec
  have hmaps : Set.MapsTo ff S1 S2 := fun x hx => (hkey x hx).1
  have hinj : Set.InjOn ff S1 := by
    intro a ha c hc hfe
    have h1 : f a = g (ff a) := (hkey a ha).2
    have h2 : f c = g (ff c) := (hkey c hc).2
    rw [hfe] at h1
    exact hf.injOn ha hc (by rw [h1, h2])
  have hsurj : Set.SurjOn ff S1 S2 := by
    intro y hy
    obtain ⟨x, hx1, hx2⟩ := hf.surjOn (hg.mapsTo hy)
    have hfe := hkey x hx1
    exact ⟨x, hx1, hg.injOn hfe.1 hy (hfe.2.symm.trans hx2)⟩
  exact ⟨hmaps, hinj, hsurj⟩

/-- WRGCVDR.hl:762 `INDENT_IN_S1_IMP_BIJ`. -/
theorem INDENT_IN_S1_IMP_BIJ {α β : Type*} {f g : α → β} {S1 : Set α} {S2 : Set β}
    (h : Set.BijOn f S1 S2) (h2 : ∀ x ∈ S1, f x = g x) : Set.BijOn g S1 S2 := by
  have hmaps : Set.MapsTo g S1 S2 := fun y hy => h2 y hy ▸ h.mapsTo hy
  have hinj : Set.InjOn g S1 := by
    intro a ha c hc hfe
    exact h.injOn ha hc (by rw [h2 a ha, h2 c hc]; exact hfe)
  have hsurj : Set.SurjOn g S1 S2 := by
    intro z hz
    obtain ⟨a, ha, hfa⟩ := h.surjOn hz
    exact ⟨a, ha, (h2 a ha).symm.trans hfa⟩
  exact ⟨hmaps, hinj, hsurj⟩

/-- WRGCVDR.hl:790 `SURJ_IMP_S2_EQ_IMAGE_S1` (HOL `SURJ` bundles
maps-to with surjectivity; rendered as the conjunction). -/
theorem SURJ_IMP_S2_EQ_IMAGE_S1 {α β : Type*} {f : α → β} {S1 : Set α} {S2 : Set β}
    (h : Set.MapsTo f S1 S2 ∧ Set.SurjOn f S1 S2) : f '' S1 = S2 := by
  refine Set.Subset.antisymm ?_ h.2
  rintro y ⟨x, hx, rfl⟩
  exact h.1 hx

/-- WRGCVDR.hl:2503 `ITER_FIXPOINT2`. -/
theorem ITER_FIXPOINT2 {α : Type*} {f : α → α} {x : α} (h : f x = x) (n : ℕ) :
    f^[n] x = x := Function.iterate_fixed h n

private theorem existsMinAux {α : Type*} [DecidableEq α] (ll : α → α → Prop) :
    ∀ n : ℕ, ∀ s : Finset α, s.card ≤ n → s.Nonempty →
      (∀ x y : α, ll x y ∨ ll y x) → (∀ x y z : α, ll x y → ll y z → ll x z) →
      ∃ v ∈ s, ∀ w ∈ s, ll v w := by
  intro n
  induction n with
  | zero =>
    intro s hcard hne _ _
    obtain ⟨x, hx⟩ := hne
    have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    exact absurd hx (by rw [hs0]; exact Finset.notMem_empty x)
  | succ k ih =>
    intro s hcard hne hconn htrans
    obtain ⟨x, hx⟩ := hne
    by_cases hall : ∀ w ∈ s, ll x w
    · exact ⟨x, hx, hall⟩
    · push_neg at hall
      obtain ⟨w, hw, hnx⟩ := hall
      have hwx : w ≠ x := by
        intro he
        apply hnx
        rw [he]
        exact (hconn x x).elim id id
      have hcard2 : (s.erase x).card ≤ k := by
        have h1 : (s.erase x).card < s.card := Finset.card_erase_lt_of_mem hx
        exact Nat.lt_succ_iff.mp (lt_of_lt_of_le h1 hcard)
      obtain ⟨v, hv, hvall⟩ :=
        ih (s.erase x) hcard2 ⟨w, Finset.mem_erase.mpr ⟨hwx, hw⟩⟩ hconn htrans
      by_cases hxv : ll x v
      · refine ⟨x, hx, ?_⟩
        intro y hy
        by_cases hyx : y = x
        · rw [hyx]; exact (hconn x x).elim id id
        · exact htrans x v y hxv (hvall y (Finset.mem_erase.mpr ⟨hyx, hy⟩))
      · refine ⟨v, Finset.mem_of_mem_erase hv, ?_⟩
        intro y hy
        by_cases hyx : y = x
        · rw [hyx]; exact (hconn x v).resolve_left hxv
        · exact hvall y (Finset.mem_erase.mpr ⟨hyx, hy⟩)

/-- WRGCVDR.hl:956 `EXISTS_SMALLEST_ELMS`: a nonempty finite set has an
`ll`-least element for any connex transitive relation. -/
theorem EXISTS_SMALLEST_ELMS {α : Type*} [DecidableEq α] (ll : α → α → Prop)
    (W : Set α) (hfin : W.Finite) (hne : W ≠ ∅)
    (hconn : ∀ x y : α, ll x y ∨ ll y x)
    (htrans : ∀ x y z : α, ll x y → ll y z → ll x z) :
    ∃ v ∈ W, ∀ w ∈ W, ll v w := by
  have hne2 : hfin.toFinset.Nonempty := by
    by_contra hc
    exact hne (Set.eq_empty_iff_forall_notMem.mpr fun x hx => hc ⟨x, by simpa using hx⟩)
  obtain ⟨v, hv, hvall⟩ :=
    existsMinAux ll hfin.toFinset.card hfin.toFinset (Nat.le_refl _) (by simpa using hne2)
      hconn htrans
  refine ⟨v, by simpa using hv, ?_⟩
  intro w hw
  exact hvall w (by simpa using hw)

/-! ## azim_cycle kit, ivs_azim_cycle, permutes of ee (WRGCVDR.hl:796–950,
1009–1281, 1594–1603) -/

/-- WRGCVDR.hl:1009 `EXIS_SMALLEST_WITH_AZIM_ORD` (minimal-azimuth element
with distance tiebreak; HOL proves it from `EXISTS_SMALLEST_ELMS` with
azim/projection connexity — genuine geometry, deferred). -/
theorem EXIS_SMALLEST_WITH_AZIM_ORD {W : Set V3} {v w p : V3}
    (h1 : ¬(W ⊆ {p})) (hfin : W.Finite) :
    ∃ u : V3, u ≠ p ∧ u ∈ W ∧ ∀ q ∈ W, q ≠ p →
      azim v w p u < azim v w p q ∨
        azim v w p u = azim v w p q ∧
          ‖projection (u - v) (w - v)‖ ≤ ‖projection (q - v) (w - v)‖ := by
  -- Proof adapted from the proved LocalAuto7.AZIM_CYCLE_BASIC_PROPERTIES:
  -- lexicographic minimizer of (azim, ‖projection‖) on W \ {p}.
  have hne : {u : V3 | u ∈ W ∧ u ≠ p}.Nonempty := by
    by_contra hc
    apply h1
    intro x hx
    by_contra hxp
    exact hc ⟨x, hx, hxp⟩
  have hf : {u : V3 | u ∈ W ∧ u ≠ p}.Finite := hfin.subset fun x hx => hx.1
  obtain ⟨q, hqin, hqmin⟩ := Set.exists_min_image
    {u : V3 | u ∈ W ∧ u ≠ p}
    (fun x => toLex (azim v w p x, ‖projection (x - v) (w - v)‖)) hf hne
  refine ⟨q, hqin.2, hqin.1, fun r hr hpr => ?_⟩
  have h := hqmin r ⟨hr, hpr⟩
  rw [Prod.Lex.toLex_le_toLex] at h
  exact h

/-- WRGCVDR.hl:1086 `AZIM_CYCLE_PROPERTIES`. -/
theorem AZIM_CYCLE_PROPERTIES {W : Set V3} {p : V3} (hsub : ¬(W ⊆ {p})) (hfin : W.Finite)
    (v w : V3) :
    azimCycle_p3 W v w p ≠ p ∧ azimCycle_p3 W v w p ∈ W ∧
      ∀ q ∈ W, q ≠ p →
        azim v w p (azimCycle_p3 W v w p) < azim v w p q ∨
          azim v w p (azimCycle_p3 W v w p) = azim v w p q ∧
            ‖projection (azimCycle_p3 W v w p - v) (w - v)‖ ≤
              ‖projection (q - v) (w - v)‖ := by
  obtain ⟨u, hu1, hu2, hu3⟩ := EXIS_SMALLEST_WITH_AZIM_ORD hsub hfin
  have hex : ∃ z : V3, z ≠ p ∧ z ∈ W ∧ ∀ q ∈ W, q ≠ p →
      azim v w p z < azim v w p q ∨
        azim v w p z = azim v w p q ∧
          ‖projection (z - v) (w - v)‖ ≤ ‖projection (q - v) (w - v)‖ :=
    ⟨u, hu1, hu2, hu3⟩
  rw [azimCycle_p3, if_neg hsub]
  exact Classical.epsilon_spec hex

/-- WRGCVDR.hl:1102 `W_SUBSET_SINGLETON_IMP_IDE`. -/
theorem W_SUBSET_SINGLETON_IMP_IDE {W : Set V3} {p : V3} (h : W ⊆ {p}) (v w : V3) :
    azimCycle_p3 W v w p = p := by
  simp only [azimCycle_p3, if_pos h]

/-- WRGCVDR.hl:832 `IDENTIFY_AZIM_CYCLE` (characterization of the chosen
cyclic successor; heavy geometry). -/
theorem IDENTIFY_AZIM_CYCLE {W : Set V3} {v w p u : V3}
    (h1 : ¬(W ⊆ {p})) (h2 : ¬Collinear3 v w p) (h3 : cyclicSet_p3 W v w)
    (h4 : u ≠ p ∧ u ∈ W)
    (h5 : ∀ q ∈ W, q ≠ p →
      azim v w p u < azim v w p q ∨
        azim v w p u = azim v w p q ∧
          ‖projection (u - v) (w - v)‖ ≤ ‖projection (q - v) (w - v)‖) :
    azimCycle_p3 W v w p = u := by
  obtain ⟨hvw, hWfin, hline, hinter⟩ := h3
  obtain ⟨hu, huW⟩ := h4
  obtain ⟨huu1, huu2, huu3⟩ := AZIM_CYCLE_PROPERTIES h1 hWfin v w
  -- both u and the ε-choice realize the minimum: the lex order is antisymmetric
  have hkey : azim v w p u = azim v w p (azimCycle_p3 W v w p) ∧
      ‖projection (u - v) (w - v)‖ ≤ ‖projection (azimCycle_p3 W v w p - v) (w - v)‖ ∧
      ‖projection (azimCycle_p3 W v w p - v) (w - v)‖ ≤ ‖projection (u - v) (w - v)‖ := by
    rcases h5 (azimCycle_p3 W v w p) huu2 huu1 with h1' | ⟨h1', h1''⟩
    · rcases huu3 u huW hu with h2' | ⟨h2', -⟩
      · linarith
      · exact absurd h2'.symm h1'.ne
    · rcases huu3 u huW hu with h2' | ⟨h2', h2''⟩
      · exact absurd h1'.symm h2'.ne
      · exact ⟨h1', h1'', h2''⟩
  -- cyclic_set's exclusion conditions, read off for u and the ε-choice
  have hmemAFF : ∀ z : V3, z ∈ W → z ∉ affineSpan ℝ ({v, w} : Set V3) := by
    intro z hz hz2
    exact (Set.eq_empty_iff_forall_notMem.mp hinter) z (Set.mem_inter hz hz2)
  have huv : u ≠ v := by
    intro he
    refine hmemAFF u huW ?_
    rw [he]
    exact mem_affineSpan ℝ (by simp)
  have huw : u ≠ w := by
    intro he
    refine hmemAFF u huW ?_
    rw [he]
    exact mem_affineSpan ℝ (by simp)
  have huucoll : ¬ Collinear ℝ ({v, w, u} : Set V3) := by
    intro hcol
    exact hmemAFF u huW
      (Collinear.mem_affineSpan_of_mem_of_ne hcol (by simp) (by simp) (by simp) hvw)
  have huucoll2 : ¬ Collinear ℝ ({v, w, azimCycle_p3 W v w p} : Set V3) := by
    intro hcol
    exact hmemAFF _ huu2
      (Collinear.mem_affineSpan_of_mem_of_ne hcol (by simp) (by simp) (by simp) hvw)
  -- equal azimuths put the ε-choice on the affGt ray through u
  have haffgt : azimCycle_p3 W v w p ∈ affGt ({v, w} : Set V3) ({u} : Set V3) :=
    (azim_eq_azim_iff h2 huucoll huucoll2).mp hkey.1
  obtain ⟨c, hc, h, hray⟩ := (affGt_pair_iff hvw huv huw).mp haffgt
  -- projection algebra along the ray
  have proj_add : ∀ (d x y : V3), projection (x + y) d = projection x d + projection y d := by
    intro d x y
    rw [projection, projection, projection, WithLp.ofLp_add 2, add_dotProduct, add_div, add_smul]
    module
  have proj_smul : ∀ (t : ℝ) (x d : V3), projection (t • x) d = t • projection x d := by
    intro t x d
    rw [projection, projection, WithLp.ofLp_smul 2, smul_dotProduct, smul_eq_mul]
    module
  have proj_self : ∀ (d : V3),
      ((d : V3) : Fin 3 → ℝ) ⬝ᵥ ((d : V3) : Fin 3 → ℝ) ≠ 0 → projection d d = 0 := by
    intro d hd
    rw [projection, div_self hd, one_smul, sub_self]
  have hse2 : ((w - v : V3) : Fin 3 → ℝ) ⬝ᵥ ((w - v : V3) : Fin 3 → ℝ) ≠ 0 := by
    intro hz
    exact hvw (sub_eq_zero.mp
      (WithLp.ofLp_injective 2 (dotProduct_self_eq_zero.mp hz))).symm
  have hproj0 : projection (w - v) (w - v) = 0 := proj_self (w - v) hse2
  have hprojray : projection (azimCycle_p3 W v w p - v) (w - v)
      = c • projection (u - v) (w - v) := by
    rw [hray, proj_add, proj_smul, proj_smul, hproj0, smul_zero, add_zero]
  have hnormeq : ‖projection (azimCycle_p3 W v w p - v) (w - v)‖
      = c * ‖projection (u - v) (w - v)‖ := by
    rw [hprojray, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  have hAc : c * ‖projection (u - v) (w - v)‖ = ‖projection (u - v) (w - v)‖ := by
    have h1' := hkey.2.1
    have h2' := hkey.2.2
    rw [hnormeq] at h1' h2'
    exact le_antisymm h2' h1'
  have hprod : ‖projection (u - v) (w - v)‖ * (c - 1) = 0 := by
    have hA := hAc
    linarith
  rcases mul_eq_zero.mp hprod with hA0 | hc1
  · -- ‖proj (u - v)‖ = 0 would put u on the line aff {v, w}
    exfalso
    apply hmemAFF u huW
    have hp0 : projection (u - v) (w - v) = 0 := norm_eq_zero.mp hA0
    rw [projection] at hp0
    set t : ℝ := ((u - v : V3) : Fin 3 → ℝ) ⬝ᵥ ((w - v : V3) : Fin 3 → ℝ) /
      (((w - v : V3) : Fin 3 → ℝ) ⬝ᵥ ((w - v : V3) : Fin 3 → ℝ)) with htdef
    have huv2 : u - v = t • (w - v) := sub_eq_zero.mp hp0
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨t, ?_⟩
    rw [AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add]
    rw [← huv2]
    abel
  · -- c = 1: the ε-choice and u differ by a multiple of v - w — excluded
    rw [sub_eq_zero.mp hc1, one_smul] at hray
    have huu_eq : u = azimCycle_p3 W v w p := by
      have hkey2 : u - azimCycle_p3 W v w p = h • (v - w) := by
        have hsplit : u - azimCycle_p3 W v w p
            = (u - v) - (azimCycle_p3 W v w p - v) := by abel
        rw [hsplit, hray]
        module
      exact hline u huW _ huu2 h hkey2
    exact huu_eq.symm

/-- WRGCVDR.hl:796 `CYCLIC_SET_IMP_NOT_COLLINEAR`. -/
theorem CYCLIC_SET_IMP_NOT_COLLINEAR {W : Set V3} {x y : V3} (h : cyclicSet_p3 W x y) :
    ∀ v ∈ W, ¬Collinear3 v x y := by
  obtain ⟨hxy, -, -, hdisj⟩ := h
  intro v hv hcol
  have hv2 : v ∈ affineSpan ℝ ({x, y} : Set V3) :=
    Collinear.mem_affineSpan_of_mem_of_ne hcol
      (by simp) (by simp) (by simp) hxy
  exact absurd (Set.mem_inter hv hv2) (by rw [hdisj]; exact Set.notMem_empty v)

/-- WRGCVDR.hl:1111 `AZIM_CYCLE_EQ_SIGMA_FAN`. -/
theorem AZIM_CYCLE_EQ_SIGMA_FAN {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v u : V3} (hu : u ∈ setOfEdge v V E) :
    azimCycle_p3 (EE_p3 v E) x v u = sigmaFan x V E v u := by
  -- Both are azimuth-minimal elements of setOfEdge v V E; uniqueness of the
  -- minimizer is `unique_azim_point_fan` (Fan.hl:711, importable, proved).
  -- (`FAN_IMP_EE_EQ_SET_OF_EDGE`/`FAN_IMP_FINITE_EE` are stated below in this
  -- file, so their proofs are inlined here.)
  have hEE : EE_p3 v E = setOfEdge v V E := UNI_E_IMP_EE_EQ_SET_OF_EDGE hfan.1 v
  have hfinEE : (EE_p3 v E).Finite :=
    hfan.2.2.1.1.subset (Set.Subset.trans (EE_SUBSET_UNIONS_E v E) hfan.1)
  by_cases hne : setOfEdge v V E = {u}
  · have hsub : EE_p3 v E ⊆ {u} := by rw [hEE]; exact hne.subset
    rw [W_SUBSET_SINGLETON_IMP_IDE hsub x v, sigmaFan, if_pos hne]
  · have hneE : ¬(EE_p3 v E ⊆ {u}) := by
      intro hc
      refine hne (Set.eq_singleton_iff_unique_mem.mpr ⟨hu, fun w hw => ?_⟩)
      exact hc (by rw [← hEE] at hw; exact hw)
    obtain ⟨hz1, hz2, hz3⟩ :=
      AZIM_CYCLE_PROPERTIES (W := EE_p3 v E) (p := u) hneE hfinEE x v
    obtain ⟨hs1, hs2, hs3⟩ := SIGMA_FAN hne hfan hu
    have hEu : {v, u} ∈ E := (properties_of_setOfEdge_fan x V E v u hfan).mpr hu
    have hEz : {v, azimCycle_p3 (EE_p3 v E) x v u} ∈ E :=
      (properties_of_setOfEdge_fan x V E v _ hfan).mpr (by rw [← hEE]; exact hz2)
    have hEs : {v, sigmaFan x V E v u} ∈ E :=
      (properties_of_setOfEdge_fan x V E v _ hfan).mpr hs1
    have hminz : azim x v u (azimCycle_p3 (EE_p3 v E) x v u)
        ≤ azim x v u (sigmaFan x V E v u) := by
      rcases hz3 (sigmaFan x V E v u) (by rw [hEE]; exact hs1) hs2 with h | h
      · exact le_of_lt h
      · exact le_of_eq h.1
    have hmins : azim x v u (sigmaFan x V E v u)
        ≤ azim x v u (azimCycle_p3 (EE_p3 v E) x v u) :=
      hs3 _ (by rw [← hEE]; exact hz2) hz1
    exact unique_azim_point_fan hfan hEu hEz hEs (le_antisymm hminz hmins)

/-- WRGCVDR.hl:1151 `IVS_AZIM_AS_SIGMA_FAN`. -/
theorem IVS_AZIM_AS_SIGMA_FAN {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v u : V3} (hu : u ∈ setOfEdge v V E) :
    ivsAzimCycle_p3 (setOfEdge v V E) x v u =
      Classical.epsilon (fun xx : V3 => xx ∈ setOfEdge v V E ∧ sigmaFan x V E v xx = u) := by
  -- The predicates agree pointwise: on `setOfEdge v V E` the proved
  -- `AZIM_CYCLE_EQ_SIGMA_FAN` identifies `azimCycle_p3` with `sigmaFan`
  -- (`UNI_E_IMP_EE_EQ_SET_OF_EDGE` is used since `FAN_IMP_EE_EQ_SET_OF_EDGE`
  -- is only stated later in this file).
  have hEE : EE_p3 v E = setOfEdge v V E := UNI_E_IMP_EE_EQ_SET_OF_EDGE hfan.1 v
  have key : ∀ z : V3, z ∈ setOfEdge v V E →
      azimCycle_p3 (setOfEdge v V E) x v z = sigmaFan x V E v z := by
    intro z hz
    rw [← hEE]
    exact AZIM_CYCLE_EQ_SIGMA_FAN hfan hz
  have hne : setOfEdge v V E ≠ ∅ := by
    intro hc
    rw [hc] at hu
    exact absurd hu (by simp)
  rw [ivsAzimCycle_p3, if_neg hne]
  refine congrArg Classical.epsilon (funext fun z => propext ?_)
  by_cases hz : z ∈ setOfEdge v V E
  · rw [key z hz]
  · simp only [hz, false_and]

/-- WRGCVDR.hl:1177 `IVS_AZIM_PROPERTIES`. -/
theorem IVS_AZIM_PROPERTIES {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v u : V3} (hu : u ∈ setOfEdge v V E) :
    ivsAzimCycle_p3 (setOfEdge v V E) x v u ∈ setOfEdge v V E ∧
      sigmaFan x V E v (ivsAzimCycle_p3 (setOfEdge v V E) x v u) = u := by
  rw [IVS_AZIM_AS_SIGMA_FAN hfan hu]
  have hEu : {v, u} ∈ E := (properties_of_setOfEdge_fan x V E v u hfan).mpr hu
  have hgu : inverse1SigmaFan x V E v u ∈ setOfEdge v V E ∧
      sigmaFan x V E v (inverse1SigmaFan x V E v u) = u :=
    ⟨(properties_of_setOfEdge_fan x V E v _ hfan).mp ((INVERSE1_SIGMA_FAN hfan).1 u hEu),
      (INVERSE1_SIGMA_FAN hfan).2.1 u hEu⟩
  exact Classical.epsilon_spec
    (p := fun z : V3 => z ∈ setOfEdge v V E ∧ sigmaFan x V E v z = u)
    ⟨inverse1SigmaFan x V E v u, hgu⟩

/-- WRGCVDR.hl:1208 `IVS_AZIM_EQ_INVERSE_SIGMA_FAN`. -/
theorem IVS_AZIM_EQ_INVERSE_SIGMA_FAN {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v u : V3} (hw : {v, u} ∈ E) :
    ivsAzimCycle_p3 (EE_p3 v E) x v u = inverse1SigmaFan x V E v u := by
  have hu : u ∈ setOfEdge v V E := (properties_of_setOfEdge_fan x V E v u hfan).mp hw
  rw [UNI_E_IMP_EE_EQ_SET_OF_EDGE hfan.1 v, IVS_AZIM_AS_SIGMA_FAN hfan hu]
  have hgu : inverse1SigmaFan x V E v u ∈ setOfEdge v V E ∧
      sigmaFan x V E v (inverse1SigmaFan x V E v u) = u :=
    ⟨(properties_of_setOfEdge_fan x V E v _ hfan).mp ((INVERSE1_SIGMA_FAN hfan).1 u hw),
      (INVERSE1_SIGMA_FAN hfan).2.1 u hw⟩
  have huniq : ∀ z : V3, z ∈ setOfEdge v V E → sigmaFan x V E v z = u →
      z = inverse1SigmaFan x V E v u := fun z hz hsig =>
    mono_sigma_fan hfan hz hgu.1 (hsig.trans hgu.2.symm)
  obtain ⟨heps1, heps2⟩ := Classical.epsilon_spec
    (p := fun z : V3 => z ∈ setOfEdge v V E ∧ sigmaFan x V E v z = u)
    ⟨inverse1SigmaFan x V E v u, hgu⟩
  exact huniq _ heps1 heps2

/-- WRGCVDR.hl:1236 `EE_OF_HYP_PERMUTES_DARTS`. -/
theorem EE_OF_HYP_PERMUTES_DARTS (x : V3) (V : Set V3) (E : Set (Set V3)) :
    permutesF_p3 (eeOfHyp_p3 x V E) (dartsOfHyp_p3 E V) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    rw [show eeOfHyp_p3 x V E d = if d ∈ dartsOfHyp_p3 E V then (d.2, d.1) else d from rfl,
      if_pos hd]
    exact V_IN_DARTS_IMP_SWICH_SO_DO hd
  · intro d hd
    rw [show eeOfHyp_p3 x V E d = if d ∈ dartsOfHyp_p3 E V then (d.2, d.1) else d from rfl,
      if_neg hd]
  · intro a ha b hb hab
    have ha' : eeOfHyp_p3 x V E a = (a.2, a.1) := by rw [eeOfHyp_p3, if_pos ha]
    have hb' : eeOfHyp_p3 x V E b = (b.2, b.1) := by rw [eeOfHyp_p3, if_pos hb]
    rw [ha', hb'] at hab
    rw [Prod.mk.injEq] at hab
    exact Prod.ext hab.2 hab.1

/-- WRGCVDR.hl:1276 `FAN_IMP_FINITE_EE`. -/
theorem FAN_IMP_FINITE_EE {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E)
    (v : V3) : (EE_p3 v E).Finite :=
  hfan.2.2.1.1.subset (Set.Subset.trans (EE_SUBSET_UNIONS_E v E) hfan.1)

/-- WRGCVDR.hl:1594 `SIG_AND_INVERSE1_SIG`. -/
theorem SIG_AND_INVERSE1_SIG {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E)
    {u w v : V3} (hw : {u, w} ∈ E) (hv : sigmaFan x V E u w = v) :
    inverse1SigmaFan x V E u v = w := by
  have hmem : w ∈ setOfEdge u V E := (properties_of_setOfEdge_fan x V E u w hfan).mp hw
  have hvo : sigmaFan x V E u w ∈ setOfEdge u V E := sigma_fan_in_setOfEdge hfan hmem
  have hve : {u, v} ∈ E := by
    rw [← hv]
    exact (properties_of_setOfEdge_fan x V E u _ hfan).mpr hvo
  have hin := INVERSE1_SIGMA_FAN (x := x) (V := V) (E := E) (v := u) hfan
  have hiv : inverse1SigmaFan x V E u v ∈ setOfEdge u V E :=
    (properties_of_setOfEdge_fan x V E u _ hfan).mp (hin.1 v hve)
  exact mono_sigma_fan (x := x) (V := V) (E := E) (v := u) hfan hiv hmem (by
    rw [hin.2.1 v hve, hv])

/-- WRGCVDR.hl:1600 `INVERSE1_SIG_AND_SIG`. -/
theorem INVERSE1_SIG_AND_SIG {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E)
    {u v w : V3} (hv : {u, v} ∈ E) (hw : inverse1SigmaFan x V E u v = w) :
    sigmaFan x V E u w = v := by
  have h2 := (INVERSE1_SIGMA_FAN (x := x) (V := V) (E := E) (v := u) hfan).2.1
  rw [← hw]
  exact h2 v hv

/-! ## nn/ff machinery and the hypermap of a fan (WRGCVDR.hl:811–826,
1302–1962, 1995–2038) -/

/-- WRGCVDR.hl:811 `SLIDABLE_PROJECTION` (repo `projection` argument order:
HOL `projection e (t % e + x)` ↔ `projection (t • e + x) e`). -/
theorem SLIDABLE_PROJECTION (t : ℝ) {e x : V3} (he : e ≠ 0) :
    projection (t • e + x) e = projection x e := by
  have hne : (e ⬝ᵥ e) ≠ 0 := by
    intro h
    have hsum : ∑ i : Fin 3, e.ofLp i * e.ofLp i = 0 := by simpa [dotProduct] using h
    have hz : e.ofLp = 0 := by
      funext i
      exact mul_self_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (e.ofLp j)).mp hsum i
          (Finset.mem_univ i))
    exact he (by simpa using hz)
  unfold projection
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul]
  rw [add_dotProduct, smul_dotProduct, add_div, add_smul]
  have h1 : (t • (e ⬝ᵥ e)) / (e ⬝ᵥ e) = t := by rw [smul_eq_mul]; field_simp
  rw [h1, add_sub_add_left_eq_sub]

/-- WRGCVDR.hl:825 `LINEAR_PROJECTION`. -/
theorem LINEAR_PROJECTION (t : ℝ) (x e : V3) :
    projection (t • x) e = t • projection x e := by
  unfold projection
  simp only [WithLp.ofLp_smul]
  rw [smul_dotProduct, smul_sub, smul_smul, smul_eq_mul, ← mul_div_assoc']



end Kepler.Text
