module

public import Kepler.Geom.Aff
public import Kepler.Geom.Coplanar
public import Kepler.Geom.LuneVolume
public import Kepler.Text.Fan.Fan
public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.LeafCell.WedgeSplit
public import Kepler.Text.Trig.SphereKit
public import Kepler.Statement
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Interval.Set.Nat
public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

/-!
# Local Fan & SCS (`ScsV39`) Core Definitions (`appendix.hl`)

Core local-fan predicates (`LocalFan`, `ConvexLocalFan`, `Dih2k`, `HasOrders`),
shared tau constants (`rhoFun`, `rho`, `cstab`, `tgt`, `dTame`, `tauFun`, `tau3`),
the `ScsV39` structure and realization sets (`BBsV39`, `BBprimeV39`, `BBprime2V39`,
`MMsV39`), the `JEJTVGB_*` registry, and arrow/slice/subdivision operators.
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Set Classical

/-! ## Local-fan primitives quoted by the appendix conclusions
(localization.hl:66-131; `local_fan`'s FAN/face/`dih2k` content over
`hypermapOfFan`, with `has_orders`/`dih2k` ported below) -/

/-- HOL `EE` (localization.hl:38): the neighbours of `v` along `S`. -/
def ee (v : V3) (S : Set (Set V3)) : Set V3 := {w | {v, w} ∈ S}

/-- HOL `azim_in_fan (v,w) E` (localization.hl:74): the fan azimuth at the
dart, `2*pi` when the vertex is 1-valent; `azim_cycle (EE v E) (vec 0) v w`
is the fan successor `sigmaFan 0 univ E v w`. -/
noncomputable def azimInFan (e : V3 × V3) (E : Set (Set V3)) : ℝ :=
  if 1 < (ee e.1 E).ncard then azim 0 e.1 e.2 (sigmaFan 0 Set.univ E e.1 e.2)
  else 2 * Real.pi

/-- HOL `rho_node1 FF v = (@w. (v,w) IN FF)` (localization.hl:115). -/
noncomputable def rhoNode1 (FF : Set (V3 × V3)) (v : V3) : V3 :=
  Classical.epsilon (fun w => (v, w) ∈ FF)

/-- HOL `ivs_rho_node1 FF v = (@a. (a,v) IN FF)` (localization.hl:117). -/
noncomputable def ivsRhoNode1 (FF : Set (V3 × V3)) (v : V3) : V3 :=
  Classical.epsilon (fun a => (a, v) ∈ FF)

/-- HOL `interior_angle1 x FF v` (localization.hl:119). -/
noncomputable def interiorAngle1 (x : V3) (FF : Set (V3 × V3)) (v : V3) : ℝ :=
  azim x v (rhoNode1 FF v) (ivsRhoNode1 FF v)

/-- HOL `sol_local E f` (localization.hl:122); `sum` <-> `setSum`
(PackingAuto2:124, `0` on infinite sets, as in HOL Light). -/
noncomputable def solLocal (E : Set (Set V3)) (f : Set (V3 × V3)) : ℝ :=
  2 * Real.pi + setSum f (fun e => azimInFan e E - Real.pi)

/-- HOL `circular V E` (localization.hl:107). -/
def Circular (V : Set V3) (E : Set (Set V3)) : Prop :=
  ∃ v w u : V3, {v, w} ∈ E ∧ u ∈ V ∧ ¬(affGt {0} {v, w} ∩ affLt {0} {u} = ∅)

/-- HOL `generic V E` (localization.hl:103). -/
def Generic (V : Set V3) (E : Set (Set V3)) : Prop :=
  ∀ v w u : V3, {v, w} ∈ E → u ∈ V → affGe {0} {v, w} ∩ affLt {0} {u} = ∅

/-- HOL `lunar (v,w) V E` (localization.hl:111). -/
def Lunar (v w : V3) (V : Set V3) (E : Set (Set V3)) : Prop :=
  ¬Circular V E ∧ {v, w} ⊆ V ∧ v ≠ w ∧ Collinear ℝ ({0, v, w} : Set V3)

/-- HOL `deformation ff V (a,b)` (localization.hl:128). -/
def Deformation (f : V3 → ℝ → V3) (V : Set V3) (a b : ℝ) : Prop :=
  (0 : ℝ) ∈ Ioo a b ∧ (∀ v ∈ V, ∀ r ∈ Ioo a b, ContinuousAt (f v) r) ∧
    ∀ v ∈ V, f v 0 = v

/-- HOL `has_orders f k` (localization.hl:20): the iterates below `k` are
nontrivial and the `k`-th is the identity.  `ITER i f = I` on functions ↦
`(f ^ i : Equiv.Perm α) = 1` (Hypermap.lean encoding note). -/
def HasOrders {α : Type*} (f : Equiv.Perm α) (k : ℕ) : Prop :=
  (∀ i, 0 < i → i < k → f ^ i ≠ 1) ∧ f ^ k = 1

/-- HOL `dih2k H k` (localization.hl:30): `CARD (dart H) = 2*k`, every dart's
face `S = face H x` satisfies `dart H = S UNION IMAGE (node_map H) S`, and
face/edge/node maps have orders `k`/`2`/`2`.  `face H x = orbit_map
(face_map H) x` ↦ `orbitMap H.faceMap x`; `dart H` ↦ `H.darts`. -/
def Dih2k {α : Type*} [DecidableEq α] (H : Hypermap α) (k : ℕ) : Prop :=
  H.darts.card = 2 * k ∧
    (∀ d ∈ H.darts, orbitMap H.faceMap d ∪ H.nodeMap '' orbitMap H.faceMap d =
      (H.darts : Set α)) ∧
    HasOrders H.faceMap k ∧ HasOrders H.edgeMap 2 ∧ HasOrders H.nodeMap 2

/-- HOL `local_fan (V,E,FF)` (WRGCVDR.hl:144 = localization.hl:66): `FAN
(vec 0,V,E)`, `FF` a hypermap face (`?x. x IN dart H /\ FF = face H x`) and
`dih2k H (CARD FF)` at `H = hypermap (HYP (vec 0,V,E))`.  Ported over the
fan chapter's dart-layer hypermap `hypermapOfFan 0 V E` (Fan.lean), whose
darts are `dart1OfFan V E`: on a fan the `HYP` kit's isolated-vertex
`self_pairs` are absent and its `azim_cycle` maps coincide with the
`sigmaFan` maps, so the face/`dih2k` content lands verbatim; the residual
`HYP`-layer bookkeeping is tracked by downstream obligations.  The lf-alpha
conjunction `∀ u ∈ V, (ee u E).ncard = 2` (no isolated vertices /
2-regular, HOL `LOFA_IMP_EE_TWO_ELMS`) is appended at the innermost `∧`,
so `hfan.1`/`hfan.1.1` projections and the two-level `∃` shape are
preserved (`ConvexLocalFan` below inherits it verbatim). -/
def LocalFan (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)) : Prop :=
  ∃ hfan : FAN 0 V E,
    ∃ x ∈ (hypermapOfFan 0 V E hfan).darts,
      FF = orbitMap (hypermapOfFan 0 V E hfan).faceMap x ∧
        Dih2k (hypermapOfFan 0 V E hfan) FF.ncard ∧
        ∀ u ∈ V, (ee u E).ncard = 2

/-- HOL `wedge_in_fan_ge (v,w) E` (localization.hl:88). -/
noncomputable def wedgeInFanGe (e : V3 × V3) (E : Set (Set V3)) : Set V3 :=
  if 1 < (ee e.1 E).ncard then wedgeGe 0 e.1 e.2 (sigmaFan 0 Set.univ E e.1 e.2)
  else Set.univ

/-- HOL `convex_local_fan (V,E,FF)` (localization.hl:92). -/
def ConvexLocalFan (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)) : Prop :=
  LocalFan V E FF ∧ ∀ x ∈ FF, azimInFan x E ≤ Real.pi ∧ V ⊆ wedgeInFanGe x E

/-! ## Shared constants and tau kit (appendix.hl:75-140) -/

/-- HOL `rho_fun` (appendix.hl:80). -/
noncomputable def rhoFun (y : ℝ) : ℝ :=
  1 + (1 / (2 * h0 - 2)) * (1 / Real.pi) * sol0 * (y - 2)

/-- HOL `Sphere.rho` (sphere.hl; used by `rho_rho_fun`). Local copy for import
hygiene — merge note: prefer a shared Sphere lane copy if one lands. -/
noncomputable def rho (y : ℝ) : ℝ := 1 + (y - 2) * (sol0 / Real.pi) / (2 * h0 - 2)

/-- HOL `rho_rho_fun` (appendix.hl:82): `rho_fun` is `Sphere.rho`. -/
theorem rho_rho_fun (y : ℝ) : rhoFun y = rho y := by
  have h20 : (2:ℝ) * h0 - 2 ≠ 0 := by norm_num [h0]
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  unfold rhoFun rho
  field_simp [h20, hpi]

/-- HOL `cstab` (appendix.hl:78) — canonical copy (LocalAnchors carries the
bridge alias `cstabAnchor`). -/
noncomputable def cstab : ℝ := 3.01

/-- HOL `tgt` (appendix.hl:106). -/
noncomputable def tgt : ℝ := 1.541

/-- HOL `d_tame` (appendix.hl:108). -/
noncomputable def dTame (n : ℕ) : ℝ :=
  if n = 3 then 0 else
    if n = 4 then 0.206 else
      if n = 5 then 0.4819 else
        if n = 6 then 0.712 else tgt

set_option linter.unusedVariables false in
/-- HOL `tau_fun` (appendix.hl:96); the `V` argument is unused in the body
(verbatim arity kept). -/
noncomputable def tauFun (V : Set V3) (E : Set (Set V3)) (f : Set (V3 × V3)) : ℝ :=
  setSum f (fun e => rhoFun (norm e.1) * azimInFan e E) -
    (Real.pi + sol0) * ((f.ncard - 2 : ℕ) : ℝ)

/-- HOL `tau3` (appendix.hl:98). -/
noncomputable def tau3 (v1 v2 v3 : V3) : ℝ :=
  rho (norm v1) * dihV 0 v1 v2 v3 + rho (norm v2) * dihV 0 v2 v3 v1 +
    rho (norm v3) * dihV 0 v3 v1 v2 - (Real.pi + sol0)

/-! ## The scs_v39 record lane (appendix.hl:199-260) -/

/-- HOL `periodic` (OXLZLEZ1.hl:59), universe-polymorphic so it also applies
to the predicate components `num->bool` of the scs record (Kepler.Text.periodic
covers only data types). -/
def Periodic {α : Sort u} (f : ℕ → α) (n : ℕ) : Prop := ∀ i, f (i + n) = f i

/-- HOL `periodic2` (appendix.hl:349), universe-polymorphic. -/
def Periodic2 {α : Sort u} (f : ℕ → ℕ → α) (n : ℕ) : Prop :=
  ∀ i j, f (i + n) j = f i j ∧ f i (j + n) = f i j

/-- HOL `peropp` (appendix.hl:199). -/
def peropp {α : Sort u} (f : ℕ → α) (k : ℕ) (i : ℕ) : α := f (k - (i % k + 1))

/-- HOL `peropp2` (appendix.hl:201). -/
def peropp2 {α : Sort u} (f : ℕ → ℕ → α) (k i j : ℕ) : α :=
  f (k - (i % k + 1)) (k - (j % k + 1))

/-- HOL `peropp_periodic` (appendix.hl:203). -/
theorem peropp_periodic {α : Sort u} (f : ℕ → α) (k : ℕ) :
    Periodic (peropp f k) k := fun i => by
  simp [peropp, Nat.add_mod_right]

/-- HOL `scs_v39`: the 10-component system type (`new_type_definition` over
`(k,d,a,alpha,beta,b,J,lo,hi,str)`, appendix.hl:216-228) ported as a
structure; the accessors `scs_k_v39`..`scs_str_v39` are the projections
(`part*`/`drop*` collapse), so `scs_str_v39 = SND(drop3(drop3 ...))` is just
the last field. -/
structure ScsV39 where
  /-- `scs_k_v39` -/
  k : ℕ
  /-- `scs_d_v39` -/
  d : ℝ
  /-- `scs_a_v39` -/
  a : ℕ → ℕ → ℝ
  /-- `scs_am_v39` -/
  am : ℕ → ℕ → ℝ
  /-- `scs_bm_v39` -/
  bm : ℕ → ℕ → ℝ
  /-- `scs_b_v39` -/
  b : ℕ → ℕ → ℝ
  /-- `scs_J_v39` -/
  J : ℕ → ℕ → Prop
  /-- `scs_lo_v39` -/
  lo : ℕ → Prop
  /-- `scs_hi_v39` -/
  hi : ℕ → Prop
  /-- `scs_str_v39` -/
  str : ℕ → Prop
  deriving Inhabited

/-- HOL `scs_components` (appendix.hl:246). -/
theorem scs_components (s : ScsV39) :
    ScsV39.mk s.k s.d s.a s.am s.bm s.b s.J s.lo s.hi s.str = s := rfl

/-- HOL `periodic_empty` (appendix.hl:387). -/
theorem periodic_empty (n : ℕ) : Periodic (fun _ => False : ℕ → Prop) n := fun _ => rfl

/-- HOL `is_scs_v39` (appendix.hl:354; the duplicated `periodic ... str`
conjunct is verbatim from the source). -/
def isScsV39 (s : ScsV39) : Prop :=
  s.d < 0.9 ∧
  3 ≤ s.k ∧
  s.k ≤ 6 ∧
  Periodic s.lo s.k ∧
  Periodic s.hi s.k ∧
  Periodic s.str s.k ∧
  Periodic s.str s.k ∧
  Periodic2 s.a s.k ∧
  Periodic2 s.am s.k ∧
  Periodic2 s.bm s.k ∧
  Periodic2 s.b s.k ∧
  Periodic2 s.J s.k ∧
  (∀ i j, s.a i j = s.a j i ∧ s.am i j = s.am j i ∧
    s.bm i j = s.bm j i ∧ s.b i j = s.b j i ∧ s.J i j = s.J j i) ∧
  (∀ i j, s.a i j ≤ s.am i j ∧ s.am i j ≤ s.bm i j ∧ s.bm i j ≤ s.b i j) ∧
  (∀ i, s.a i i = 0) ∧
  (∀ i j, i < s.k ∧ j < s.k ∧ i ≠ j → 2 ≤ s.a i j) ∧
  (∀ i, s.k = 3 → s.b i (i + 1) < 4) ∧
  (∀ i, 3 < s.k → s.b i (i + 1) ≤ cstab) ∧
  (∀ i j, s.J i j → j % s.k = (i + 1) % s.k ∨ i % s.k = (j + 1) % s.k) ∧
  (∀ i j, s.J i j → s.a i j = Real.sqrt 8 ∧ s.b i j = cstab) ∧
  {i | i < s.k ∧ (2 * h0 < s.b i (i + 1) ∨ 2 < s.a i (i + 1))}.ncard + s.k ≤ 6

/-- HOL `unadorned_v39` (appendix.hl:384). -/
def unadornedV39 (s : ScsV39) : Prop :=
  s.lo = (fun _ => False : ℕ → Prop) ∧ s.hi = (fun _ => False : ℕ → Prop) ∧ s.str = (fun _ => False : ℕ → Prop) ∧
    s.a = s.am ∧ s.b = s.bm

/-- HOL `mk_unadorned_v39` (appendix.hl:448). -/
def mkUnadornedV39 (k : ℕ) (d : ℝ) (a b : ℕ → ℕ → ℝ) : ScsV39 :=
  ScsV39.mk k d a a b b (fun _ _ => False) (fun _ => False : ℕ → Prop) (fun _ => False : ℕ → Prop)
    (fun _ => False : ℕ → Prop)

/-- HOL `is_ear_v39` (appendix.hl:408). -/
def isEarV39 (s : ScsV39) : Prop :=
  isScsV39 s ∧ unadornedV39 s ∧ s.k = 3 ∧ s.d = 0.11 ∧ (∀ i, s.b i i = 0) ∧
  ∃ i, {j | j < 3 ∧ s.J j (j + 1)} = {i} ∧
    s.a i (i + 1) = Real.sqrt 8 ∧ s.b i (i + 1) = cstab ∧
    (∀ j, j < 3 ∧ j ≠ i → s.a j (j + 1) = 2 ∧ s.b j (j + 1) = 2 * h0)

/-- HOL `BBs_v39 s vv` (appendix.hl:418): the scs realisation predicate over
the tuple accessors (`IMAGE vv (:num)` <-> `Set.range vv`). -/
def BBsV39 (s : ScsV39) (vv : ℕ → V3) : Prop :=
  Set.range vv ⊆ ballAnnulus ∧
  Periodic vv s.k ∧
  (∀ i j, s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j) ∧
  (s.k ≤ 3 ∨ ConvexLocalFan (Set.range vv)
    (Set.range fun i => {vv i, vv (i + 1)}) (Set.range fun i => (vv i, vv (i + 1))))

/-- HOL `dsv_v39` (appendix.hl:427). -/
noncomputable def dsvV39 (s : ScsV39) (vv : ℕ → V3) : ℝ :=
  s.d + 0.1 * (if isEarV39 s then 1 else -1) *
    setSum {i | i < s.k ∧ s.J i (i + 1)}
      (fun i => cstab - dist (vv i) (vv (i + 1)))

/-- HOL `dsv_J_empty` (appendix.hl:431). -/
theorem dsv_J_empty (s : ScsV39) (vv : ℕ → V3) (hJ : s.J = fun _ _ => False) :
    dsvV39 s vv = s.d := by
  unfold dsvV39
  rw [hJ]
  simp [setSum]

/-- HOL `taustar_v39` (appendix.hl:441). -/
noncomputable def taustarV39 (s : ScsV39) (vv : ℕ → V3) : ℝ :=
  if s.k ≤ 3 then tau3 (vv 0) (vv 1) (vv 2) - dsvV39 s vv
  else
    tauFun (Set.range vv) (Set.range fun i => {vv i, vv (i + 1)})
      (Set.range fun i => (vv i, vv (i + 1))) - dsvV39 s vv

/-- HOL `cs_adj` (appendix.hl:451). -/
def csAdj (k : ℕ) (a1 a2 : ℝ) (i j : ℕ) : ℝ :=
  if i % k = j % k then 0
  else if j % k = (i + 1) % k ∨ (j + 1) % k = i % k then a1 else a2

/-- HOL `psort` (appendix.hl:455). -/
def psort (k : ℕ) (u : ℕ × ℕ) : ℕ × ℕ :=
  let i := u.1 % k
  let j := u.2 % k
  if i ≤ j then (i, j) else (j, i)

/- Private psort/Periodic2 toolkit for this file's `*_concl` discharges
(scsStabDiagV39/restriction bookkeeping). -/
theorem la1psort_cases {k i j x y : ℕ} (heq : psort k (i, j) = psort k (x, y)) :
    (i % k = x % k ∧ j % k = y % k) ∨ (i % k = y % k ∧ j % k = x % k) := by
  simp only [psort] at heq
  split at heq <;> split at heq <;>
    simp only [Prod.mk.injEq] at heq
  · exact Or.inl heq
  · exact Or.inr heq
  · exact Or.inr ⟨heq.2, heq.1⟩
  · exact Or.inl ⟨heq.2, heq.1⟩

theorem la1psort_symm (k i j : ℕ) : psort k (i, j) = psort k (j, i) := by
  simp only [psort]
  by_cases h : i % k ≤ j % k
  · by_cases h2 : j % k ≤ i % k
    · rw [Nat.le_antisymm h h2]
    · simp [h, h2]
  · have h2 : j % k ≤ i % k := Nat.le_of_lt (by omega)
    simp [h, h2]

theorem la1psort_add_left (k : ℕ) (i j : ℕ) :
    psort k (i + k, j) = psort k (i, j) := by
  have h : (i + k) % k = i % k := by
    rw [Nat.add_comm]
    exact Nat.add_mod_left k i
  simp only [psort, h]

theorem la1periodic2_mod {α : Sort u} {f : ℕ → ℕ → α} {k : ℕ}
    (h : Periodic2 f k) (i j : ℕ) : f i j = f (i % k) (j % k) := by
  have step1 : ∀ (n : ℕ) (x : ℕ), f (x + n * k) j = f x j := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ m ih =>
        intro x
        have he : x + (m + 1) * k = (x + m * k) + k := by rw [Nat.succ_mul, Nat.add_assoc]
        rw [he, (h (x + m * k) j).1]
        exact ih x
  have step2 : ∀ (n : ℕ) (x y : ℕ), f x (y + n * k) = f x y := by
    intro n
    induction n with
    | zero => intro x y; simp
    | succ m ih =>
        intro x y
        have he : y + (m + 1) * k = (y + m * k) + k := by rw [Nat.succ_mul, Nat.add_assoc]
        rw [he, (h x (y + m * k)).2]
        exact ih x y
  have main1 : ∀ x : ℕ, f x j = f (x % k) j := by
    intro x
    have hx := step1 (x / k) (x % k)
    rw [Nat.mul_comm, Nat.mod_add_div] at hx
    exact hx
  have main2 : ∀ (x y : ℕ), f x y = f x (y % k) := by
    intro x y
    have hy := step2 (y / k) x (y % k)
    rw [Nat.mul_comm, Nat.mod_add_div] at hy
    exact hy
  rw [main1 i, main2]

theorem la1periodic_mul {α : Sort u} {f : ℕ → α} {k : ℕ} (h : Periodic f k) :
    ∀ n x, f (x + n * k) = f x := by
  intro n
  induction n with
  | zero => intro x; simp
  | succ m ih =>
      intro x
      have he : x + (m + 1) * k = (x + m * k) + k := by rw [Nat.succ_mul, Nat.add_assoc]
      rw [he, h]
      exact ih x

theorem la1periodic_mod {α : Sort u} {f : ℕ → α} {k : ℕ} (h : Periodic f k)
    (x : ℕ) : f x = f (x % k) := by
  have hx := la1periodic_mul h (x / k) (x % k)
  have he : x % k + x / k * k = x := by rw [Nat.mul_comm]; exact Nat.mod_add_div x k
  rw [he] at hx
  exact hx

/-- HOL `ASSOCD_v39` (appendix.hl:465; list recursion). Data-typed (`Type`):
the Prop-valued `J` list uses (appendix.hl:641/650 term-lets) are skipped. -/
noncomputable def assocdV39 {β : Type u} (a : ℕ × ℕ) : List ((ℕ × ℕ) × β) → β → β
  | [], d => d
  | h :: t, d => if a = h.1 then h.2 else assocdV39 a t d

/-- HOL `funlist_v39` (appendix.hl:469; `&0` diagonal). -/
noncomputable def funlistV39 (data : List ((ℕ × ℕ) × ℝ)) (d : ℝ) (k i j : ℕ) : ℝ :=
  if i % k = j % k then 0
  else assocdV39 (psort k (i, j)) (data.map (fun p => (psort k p.1, p.2))) d

/-- HOL `funlistA_v39` (appendix.hl:474; diagonal carried). Data-typed:
the `bool`-valued `J` list uses are skipped term-lets. -/
noncomputable def funlistAV39 {A : Type u} (data : List ((ℕ × ℕ) × A)) (diag : A) (dflt : A)
    (k i j : ℕ) : A :=
  if i % k = j % k then diag
  else assocdV39 (psort k (i, j)) (data.map (fun p => (psort k p.1, p.2))) dflt

/-- HOL `override` (appendix.hl:479). -/
noncomputable def override (a : ℕ → ℕ → ℝ) (k : ℕ) (u : ℕ × ℕ) (d : ℝ) (i j : ℕ) : ℝ :=
  if psort k u = psort k (i, j) then d else a i j

/-- HOL `s_init_list_v39` (appendix.hl:484): the eight initial systems
(`upperbd = &6`, `a_pro` inlined as `aPro`). -/
noncomputable def sInitListV39 : List ScsV39 :=
  let upperbd : ℝ := 6
  let aPro : ℕ → ℝ → ℝ → ℝ → ℕ → ℕ → ℝ := fun k p a1 a2 i j =>
    if i % k = j % k then 0
    else if ({i % k, j % k} : Set ℕ) = {0, 1} then p
    else if j % k = (i + 1) % k ∨ (j + 1) % k = i % k then a1 else a2
  [ mkUnadornedV39 6 (dTame 6) (csAdj 6 2 (2 * h0)) (csAdj 6 (2 * h0) upperbd),
    mkUnadornedV39 5 (dTame 5) (csAdj 5 2 (2 * h0)) (csAdj 5 (2 * h0) upperbd),
    mkUnadornedV39 4 (dTame 4) (csAdj 4 2 (2 * h0)) (csAdj 4 (2 * h0) upperbd),
    mkUnadornedV39 3 (dTame 3) (csAdj 3 2 (2 * h0)) (csAdj 3 (2 * h0) upperbd),
    mkUnadornedV39 5 0.616 (csAdj 5 2 (Real.sqrt 8)) (csAdj 5 (2 * h0) upperbd),
    mkUnadornedV39 4 0.467 (csAdj 4 2 3) (csAdj 4 (2 * h0) upperbd),
    mkUnadornedV39 5 0.616 (aPro 5 (2 * h0) 2 (2 * h0))
      (aPro 5 (Real.sqrt 8) (2 * h0) upperbd),
    mkUnadornedV39 4 0.477 (aPro 4 (2 * h0) 2 (Real.sqrt 8))
      (aPro 4 (Real.sqrt 8) (2 * h0) upperbd)]

/-! ## JEJTVGB registry (appendix.hl:116-195)

The six statements and their `list_mk_conj` are TERM bindings in HOL
(`let X_concl = `stmt``) and `JEJTVGB_assume_v39` is the `new_definition` of
the conjunction; `ZITHLQN_concl`/`EAPGLE_concl` reference it as a PROPOSITION.
They are therefore carried as Prop-valued defs; the discharging theorems of a
later wave will take these names. -/

/-- HOL `JEJTVGB_std_concl` (appendix.hl:116). -/
def JEJTVGB_std_concl : Prop :=
  ∀ (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)),
    ConvexLocalFan V E FF → Kepler.Packing V → V ⊆ ballAnnulus →
    4 ≤ V.ncard → V.ncard ≤ 6 →
    (∀ v w : V3, v ≠ w → v ∈ V → w ∈ V → {v, w} ∉ E → 2 * h0 ≤ dist v w) →
    (∀ v w : V3, {v, w} ∈ E → 2 ≤ dist v w ∧ dist v w ≤ 2 * h0) →
    dTame V.ncard ≤ tauFun V E FF

/-- HOL `JEJTVGB_std3_concl` (appendix.hl:126). -/
def JEJTVGB_std3_concl : Prop :=
  ∀ v1 v2 v3 : V3, 2 ≤ norm v1 → 2 ≤ norm v2 → 2 ≤ norm v3 →
    norm v1 ≤ 2 * h0 → norm v2 ≤ 2 * h0 → norm v3 ≤ 2 * h0 →
    2 ≤ dist v1 v2 → 2 ≤ dist v1 v3 → 2 ≤ dist v2 v3 →
    dist v1 v2 ≤ 2 * h0 → dist v1 v3 ≤ 2 * h0 → dist v2 v3 ≤ 2 * h0 →
    0 ≤ tau3 v1 v2 v3

/-- HOL `JEJTVGB_pent_diag_concl` (appendix.hl:142). -/
def JEJTVGB_pent_diag_concl : Prop :=
  ∀ (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)),
    ConvexLocalFan V E FF → Kepler.Packing V → V ⊆ ballAnnulus →
    V.ncard = 5 →
    (∀ v w : V3, v ≠ w → v ∈ V → w ∈ V → {v, w} ∉ E →
      Real.sqrt 8 ≤ dist v w) →
    (∀ v w : V3, {v, w} ∈ E → 2 ≤ dist v w ∧ dist v w ≤ 2 * h0) →
    0.616 ≤ tauFun V E FF

/-- HOL `JEJTVGB_pent_pro_concl` (appendix.hl:152). -/
def JEJTVGB_pent_pro_concl : Prop :=
  ∀ (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)),
    ConvexLocalFan V E FF → Kepler.Packing V → V ⊆ ballAnnulus →
    V.ncard = 5 →
    (∀ v w : V3, v ≠ w → v ∈ V → w ∈ V → {v, w} ∉ E → 2 * h0 ≤ dist v w) →
    (∃ v0 w0 : V3, (∀ v w : V3, {v, w} ∈ E → {v, w} ≠ ({v0, w0} : Set V3) →
        2 ≤ dist v w ∧ dist v w ≤ 2 * h0) ∧ {v0, w0} ∈ E ∧
      2 * h0 ≤ dist v0 w0 ∧ dist v0 w0 ≤ Real.sqrt 8) →
    0.616 ≤ tauFun V E FF

/-- HOL `JEJTVGB_quad_pro_concl` (appendix.hl:166). -/
def JEJTVGB_quad_pro_concl : Prop :=
  ∀ (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)),
    ConvexLocalFan V E FF → Kepler.Packing V → V ⊆ ballAnnulus →
    V.ncard = 4 →
    (∀ v w : V3, v ≠ w → v ∈ V → w ∈ V → {v, w} ∉ E →
      Real.sqrt 8 ≤ dist v w) →
    (∃ v0 w0 : V3, (∀ v w : V3, {v, w} ∈ E → {v, w} ≠ ({v0, w0} : Set V3) →
        2 ≤ dist v w ∧ dist v w ≤ 2 * h0) ∧ {v0, w0} ∈ E ∧
      2 * h0 ≤ dist v0 w0 ∧ dist v0 w0 ≤ Real.sqrt 8) →
    0.477 ≤ tauFun V E FF

/-- HOL `JEJTVGB_quad_diag_concl` (appendix.hl:180; `0.467` is the 2013-06-03
correction). -/
def JEJTVGB_quad_diag_concl : Prop :=
  ∀ (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)),
    ConvexLocalFan V E FF → Kepler.Packing V → V ⊆ ballAnnulus →
    V.ncard = 4 →
    (∀ v w : V3, v ≠ w → v ∈ V → w ∈ V → {v, w} ∉ E → 3 ≤ dist v w) →
    (∀ v w : V3, {v, w} ∈ E → 2 ≤ dist v w ∧ dist v w ≤ 2 * h0) →
    0.467 ≤ tauFun V E FF

/-- HOL `JEJTVGB_concl` (appendix.hl:190): `list_mk_conj` of the six items
above, in source order. -/
def JEJTVGB_concl : Prop :=
  JEJTVGB_std_concl ∧ JEJTVGB_std3_concl ∧ JEJTVGB_pent_diag_concl ∧
    JEJTVGB_pent_pro_concl ∧ JEJTVGB_quad_pro_concl ∧ JEJTVGB_quad_diag_concl

/-- HOL `JEJTVGB_assume_v39` (appendix.hl:195): `new_definition` of the
JEJTVGB conjunction. -/
def JEJTVGB_assume_v39 : Prop := JEJTVGB_concl

/-- HOL `min_num`: the least element of a set of naturals (`LEAST`; junk on
`∅`, rendered via choice). -/
noncomputable def minNum (S : Set ℕ) : ℕ :=
  Classical.epsilon (fun n => n ∈ S ∧ ∀ m ∈ S, n ≤ m)

/-- `minNum` spec: on a nonempty set the choice lands on an attained minimum
(well-ordering). -/
theorem la1minNum_spec (S : Set ℕ) (hne : S.Nonempty) :
    minNum S ∈ S ∧ ∀ m ∈ S, minNum S ≤ m := by
  have hex : ∃ n : ℕ, n ∈ S ∧ ∀ m ∈ S, n ≤ m :=
    ⟨sInf S, Nat.sInf_mem hne, fun m hm => Nat.sInf_le hm⟩
  exact Classical.epsilon_spec hex

/-- HOL `BBprime_v39` (appendix.hl:656). -/
def BBprimeV39 (s : ScsV39) : Set (ℕ → V3) :=
  {vv | BBsV39 s vv ∧ (∀ ww, BBsV39 s ww → taustarV39 s vv ≤ taustarV39 s ww) ∧
    taustarV39 s vv < 0}

/-- HOL `BBindex_v39` (appendix.hl:659). -/
noncomputable def BBindexV39 (s : ScsV39) (vv : ℕ → V3) : ℕ :=
  {i | i < s.k ∧ s.a i (i + 1) = dist (vv i) (vv (i + 1))}.ncard

/-- HOL `BBindex_min_v39` (appendix.hl:662). -/
noncomputable def BBindexMinV39 (s : ScsV39) : ℕ :=
  minNum (BBindexV39 s '' BBprimeV39 s)

/-- HOL `BBprime2_v39` (appendix.hl:665). -/
def BBprime2V39 (s : ScsV39) : Set (ℕ → V3) :=
  {vv | vv ∈ BBprimeV39 s ∧ BBindexV39 s vv = BBindexMinV39 s}

/-- HOL `MMs_v39` (appendix.hl:668). -/
def MMsV39 (s : ScsV39) : Set (ℕ → V3) :=
  {vv | vv ∈ BBprime2V39 s ∧
    (∀ i, s.str i → azim 0 (vv i) (vv (i + 1)) (vv (i + (s.k - 1))) = Real.pi) ∧
    (∀ i, s.lo i → norm (vv i) = 2) ∧
    (∀ i, s.hi i → norm (vv i) = 2 * h0) ∧
    (∀ i j, s.am i j ≤ dist (vv i) (vv j)) ∧
    (∀ i j, dist (vv i) (vv j) ≤ s.bm i j)}

/-- `BBindex_min` is dominated by every `BBprime` index. -/
theorem la1bbindexMin_le (s : ScsV39) {v : ℕ → V3} (hv : v ∈ BBprimeV39 s) :
    BBindexMinV39 s ≤ BBindexV39 s v := by
  have himg : (BBindexV39 s '' BBprimeV39 s).Nonempty := ⟨BBindexV39 s v, v, hv, rfl⟩
  exact (la1minNum_spec _ himg).2 _ ⟨v, hv, rfl⟩

/-- `BBindex_min` is attained (at a `BBprime` member). -/
theorem la1bbindexMin_attained (s : ScsV39) (z : ℕ → V3)
    (hz : z ∈ BBprimeV39 s) : ∃ w, w ∈ BBprimeV39 s ∧ BBindexV39 s w = BBindexMinV39 s := by
  have himg : (BBindexV39 s '' BBprimeV39 s).Nonempty := ⟨BBindexV39 s z, z, hz, rfl⟩
  obtain ⟨hmin, -⟩ := la1minNum_spec _ himg
  obtain ⟨w, hw, hwval⟩ := hmin
  exact ⟨w, hw, hwval⟩

/-- HOL `unadorned_MMs_concl` (appendix.hl:676). Discharged 2026-09-30
(LocalAuto1 lane): unadorned kills the str/lo/hi clauses and identifies the
am/bm clauses with the BBs bounds. -/
theorem unadorned_MMs_concl :
    ∀ s : ScsV39, unadornedV39 s → MMsV39 s = BBprime2V39 s := by
  intro s ⟨hlo, hhi, hstr, ham, hbm⟩
  ext vv
  simp only [MMsV39, BBprime2V39, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hb2, -, -, -, -, -⟩
    exact hb2
  · rintro ⟨⟨hBB, hmin, hneg⟩, hidx⟩
    refine ⟨⟨⟨hBB, hmin, hneg⟩, hidx⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [hstr] at hi
      exact hi.elim
    · intro i hi
      rw [hlo] at hi
      exact hi.elim
    · intro i hi
      rw [hhi] at hi
      exact hi.elim
    · intro i j
      exact ham ▸ (hBB.2.2.1 i j).1
    · intro i j
      exact hbm ▸ (hBB.2.2.1 i j).2

/-- HOL `scs_M` (appendix.hl:875). -/
def scsM (s : ScsV39) : Set ℕ :=
  {i | i < s.k ∧ (2 * h0 < s.b i (i + 1) ∨ 2 < s.a i (i + 1))}

/-- HOL `scs_basic_v39` (appendix.hl:834; the `scs_basic` new_definition). -/
def scsBasicV39 (s : ScsV39) : Prop :=
  unadornedV39 s ∧ ∀ i j, s.J i j = False

/-- HOL `scs_inj` (appendix.hl:837). -/
theorem scs_inj (s s' : ScsV39) (h1 : scsBasicV39 s) (h1' : scsBasicV39 s')
    (hd : s.d = s'.d) (hk : s.k = s'.k) (ha : s.a = s'.a) (hb : s.b = s'.b) :
    s = s' := by
  obtain ⟨hu, hJ⟩ := h1
  obtain ⟨hlo, hhi, hstr, ham, hbm⟩ := hu
  obtain ⟨hu', hJ'⟩ := h1'
  obtain ⟨hlo', hhi', hstr', ham', hbm'⟩ := hu'
  have hJeq : ∀ i j, s.J i j = False := hJ
  have hJeq' : ∀ i j, s'.J i j = False := hJ'
  have e : s = ScsV39.mk s.k s.d s.a s.am s.bm s.b s.J s.lo s.hi s.str := rfl
  have e' : s' = ScsV39.mk s'.k s'.d s'.a s'.am s'.bm s'.b s'.J s'.lo s'.hi s'.str := rfl
  rw [e, e', ScsV39.mk.injEq]
  refine ⟨hk, hd, ha, ?_, ?_, hb, ?_, ?_, ?_, ?_⟩
  · exact ham.symm.trans (ha.trans ham')
  · exact hbm.symm.trans (hb.trans hbm')
  · exact funext fun i => funext fun j => (hJeq i j).trans (hJeq' i j).symm
  · exact hlo.trans hlo'.symm
  · exact hhi.trans hhi'.symm
  · exact hstr.trans hstr'.symm

/-! ## Arrow / slice / restriction toolkit (appendix.hl:704-833) -/

/-- HOL `scs_generic` (appendix.hl:821). -/
def scsGeneric (v : ℕ → V3) : Prop :=
  Generic (Set.range v) (Set.range fun i => {v i, v (i + 1)})

/-- HOL `scs_is_str` (appendix.hl:825). -/
def scsIsStr (s : ScsV39) (vv : ℕ → V3) (i : ℕ) : Prop :=
  azim 0 (vv i) (vv (i + 1)) (vv (i + (s.k - 1))) = Real.pi

/-- HOL `scs_arrow_v39` (appendix.hl:804). -/
def scsArrowV39 (S1 S2 : Set ScsV39) : Prop :=
  (∀ s ∈ S2, isScsV39 s) ∧
    ((∀ s ∈ S1, MMsV39 s = ∅) ∨ ∃ s ∈ S2, MMsV39 s ≠ ∅)

/-- HOL `scs_diag` (appendix.hl:769). -/
def scsDiag (k i j : ℕ) : Prop :=
  ¬(i % k = j % k) ∧ ¬((i + 1) % k = j % k) ∧ ¬(i % k = (j + 1) % k)

/-- A diagonal pair never lands in the psort-class of an adjacent pair
(`x, x+1`); key step for the neighbour-preservation of `scsStabDiagV39`. -/
theorem la1psort_diag (k : ℕ) {i j x : ℕ} (hd : scsDiag k i j)
    (heq : psort k (i, j) = psort k (x, x + 1)) : False := by
  obtain hc | hc := la1psort_cases heq
  · refine hd.2.1 ?_
    rw [← Nat.mod_add_mod i k 1, hc.1, hc.2]
    exact Nat.mod_add_mod x k 1
  · refine hd.2.2 ?_
    rw [← Nat.mod_add_mod j k 1, hc.1, hc.2]
    exact (Nat.mod_add_mod x k 1).symm

/-- `csAdj 6 a1 a2` is constant on a `psort`-class of a diagonal pair
(`scsDiag`): the class never lands on the 0/adjacent slots, so the value is
the far constant `a2` throughout the class. -/
theorem la1csAdj_diag6 {a1 a2 : ℝ} {i j x y : ℕ}
    (hxy : (x % 6 = i % 6 ∧ y % 6 = j % 6) ∨ (x % 6 = j % 6 ∧ y % 6 = i % 6))
    (hd : scsDiag 6 i j) : csAdj 6 a1 a2 x y = a2 := by
  obtain ⟨hd1, hd2, hd3⟩ := hd
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [csAdj, h1, h2]
    split
    · exfalso; omega
    split
    · exfalso; omega
    · rfl
  · simp only [csAdj, h1, h2]
    split
    · exfalso; omega
    split
    · exfalso; omega
    · rfl

/-- HOL `scs_stab_diag_v39` (appendix.hl:828). -/
noncomputable def scsStabDiagV39 (s : ScsV39) (i j : ℕ) : ScsV39 :=
  let k := s.k
  let b' : ℕ → ℕ → ℝ := fun i' j' =>
    if psort k (i, j) = psort k (i', j') then cstab else s.b i' j'
  mkUnadornedV39 k s.d s.a b'

/-- HOL `scs_half_slice_v39` (appendix.hl:776). -/
noncomputable def scsHalfSliceV39 (s : ScsV39) (p q : ℕ) (d' : ℝ) (mkj : Prop) :
    ScsV39 :=
  let p' := p % s.k
  let k' := (q + 1 + (s.k - p')) % s.k
  let mod2 : (ℕ → ℕ → ℝ) → ℕ → ℕ → ℝ := fun f j j' => f (j % k' + p') (j' % k' + p')
  let mod2b : (ℕ → ℕ → Prop) → ℕ → ℕ → Prop := fun f j j' =>
    f (j % k' + p') (j' % k' + p')
  let a1 : ℕ → ℕ → ℝ := fun i'' j'' =>
    if ({i'' % k', j'' % k'} : Set ℕ) = {0, k' - 1} then s.am p q
    else mod2 s.a i'' j''
  let b1 : ℕ → ℕ → ℝ := fun i'' j'' =>
    if ({i'' % k', j'' % k'} : Set ℕ) = {0, k' - 1} then s.bm p q
    else mod2 s.b i'' j''
  let J : ℕ → ℕ → Prop := fun i'' j'' =>
    if ({i'' % k', j'' % k'} : Set ℕ) = {0, k' - 1} then mkj
    else mod2b s.J i'' j''
  ScsV39.mk k' d' a1 a1 b1 b1 J (fun _ => False) (fun _ => False)
    (fun _ => False)

/-- HOL `scs_slice_v39` (appendix.hl:788). -/
noncomputable def scsSliceV39 (s : ScsV39) (p q : ℕ) (d' d'' : ℝ) (mkj : Prop) :
    ScsV39 × ScsV39 :=
  (scsHalfSliceV39 s p q d' mkj, scsHalfSliceV39 s q p d'' mkj)

/-- HOL `is_scs_slice_v39` (appendix.hl:792). -/
noncomputable def isScsSliceV39 (s s' s'' : ScsV39) (p q : ℕ) : Prop :=
  let d' := s'.d
  let d'' := s''.d
  let mkj := s'.J 0 (s'.k - 1)
  (s', s'') = scsSliceV39 s p q d' d'' mkj ∧ d' < 0.9 ∧ d'' < 0.9 ∧
    s.d ≤ d' + d'' ∧ s.bm p q < 4 ∧ (s.k = 4 ∨ s.bm p q ≤ cstab) ∧
    (mkj → (isEarV39 s' ∨ isEarV39 s''))

/-- HOL `scs_prop_equ_v39` (appendix.hl:755). -/
def scsPropEquV39 (s : ScsV39) (i : ℕ) : ScsV39 :=
  ScsV39.mk s.k s.d (fun j j' => s.a (i + j) (i + j'))
    (fun j j' => s.am (i + j) (i + j')) (fun j j' => s.bm (i + j) (i + j'))
    (fun j j' => s.b (i + j) (i + j')) (fun j j' => s.J (i + j) (i + j'))
    (fun j => s.lo (i + j)) (fun j => s.hi (i + j)) (fun j => s.str (i + j))

/-- HOL `scs_opp_v39` (appendix.hl:763). -/
def scsOppV39 (s : ScsV39) : ScsV39 :=
  let k := s.k
  ScsV39.mk s.k s.d (peropp2 s.a k) (peropp2 s.am k) (peropp2 s.bm k) (peropp2 s.b k)
    (peropp2 s.J k) (peropp s.lo k) (peropp s.hi k) (peropp s.str k)

/-- HOL `transfer_v39` (appendix.hl:744). -/
def transferV39 (s t : ScsV39) : Prop :=
  (isEarV39 s → s = t) ∧ isScsV39 t ∧ unadornedV39 t ∧ s.d ≤ t.d ∧ t.k = s.k ∧
    (∀ i j, t.a i j ≤ s.a i j) ∧ (∀ i j, s.b i j ≤ t.b i j) ∧
    (∀ i j, t.J i j → s.J i j)

/-- HOL `restriction_typ1_v39` (appendix.hl:716). -/
def restrictionTyp1V39 (s : ScsV39) : ScsV39 :=
  ScsV39.mk s.k s.d s.a s.am s.bm s.bm s.J s.lo s.hi s.str

/-- HOL `restriction_typ2_v39` (appendix.hl:719). -/
def restrictionTyp2V39 (s : ScsV39) : ScsV39 :=
  ScsV39.mk s.k s.d s.am s.am s.am s.am s.J s.lo s.hi s.str

/-- HOL `restriction_cs1_v39` (appendix.hl:723). -/
noncomputable def restrictionCs1V39 (s : ScsV39) (p q : ℕ) (c : ℝ) : ScsV39 :=
  let b1 := override s.b s.k (p, q) c
  let bm := if c < s.bm p q then override s.bm s.k (p, q) c else s.bm
  ScsV39.mk s.k s.d s.a s.am bm b1 s.J s.lo s.hi s.str

/-- HOL `restriction_cs2_v39` (appendix.hl:730). -/
noncomputable def restrictionCs2V39 (s : ScsV39) (p q : ℕ) (c : ℝ) : ScsV39 :=
  let a1 := override s.a s.k (p, q) c
  let am := if s.am p q < c then override s.am s.k (p, q) c else s.am
  ScsV39.mk s.k s.d a1 am s.bm s.b s.J s.lo s.hi s.str

/-- HOL `subdiv_v39` (appendix.hl:737). -/
noncomputable def subdivV39 (s : ScsV39) (p q : ℕ) (c : ℝ) : List ScsV39 :=
  if c ≤ s.a p q then [s]
  else if c ≤ s.am p q then [restrictionCs2V39 s p q c]
  else if c < s.bm p q then [restrictionCs1V39 s p q c, restrictionCs2V39 s p q c]
  else if c < s.b p q then [restrictionCs1V39 s p q c] else [s]

/-- HOL `xrr` (appendix.hl:809). -/
noncomputable def xrr (y1 y2 y6 : ℝ) : ℝ :=
  8 * (1 - (y1 * y1 + y2 * y2 - y6 * y6) / (2 * y1 * y2))

/- `deltaX4`/`deltaX5` (HOL `delta_x4`/`delta_x5`, sphere.hl:110 / Nonlin_def.hl:435)
are canonical in `Kepler.Text.SphereKit` (imported above; `deltaX5` there is the
corrected 6-term body — DEDUP 2026-09-17, local copies removed to fix the
co-import clash). `mkSimplex1` below resolves against the canonical defs. -/

/-- HOL `mk_simplex1` (appendix.hl:862); `cross` <-> `cross3`
(PackingAuto18:86), `%` <-> `•`. BODY-FIX 2026-09-17: the `d5` coefficient
now picks up the corrected `deltaX5` (was the 4-term mis-port), so this
def's value has changed; the body is unchanged. -/
noncomputable def mkSimplex1 (v0 v1 v2 : V3) (x1 x2 x3 x4 x5 x6 : ℝ) : V3 :=
  let uinv := 1 / upsX x1 x2 x6
  let d := deltaX x1 x2 x3 x4 x5 x6
  let d5 := deltaX5 x1 x2 x3 x4 x5 x6
  let d4 := deltaX4 x1 x2 x3 x4 x5 x6
  let vcross := cross3 (v1 - v0) (v2 - v0)
  v0 + uinv • ((2 * Real.sqrt d) • vcross + d5 • (v1 - v0) + d4 • (v2 - v0))

/-- HOL `mk_planar2` (appendix.hl:870); flyspeck `mk_planar` is identified
with this def at the EYYPQDW2/EYYPQDW3 call sites (same argument shape). -/
noncomputable def mkPlanar2 (v0 v1 v2 : V3) (x1 x2 x3 x5 x6 s : ℝ) : V3 :=
  let vcross := cross3 (v1 - v0) (cross3 (v1 - v0) (v2 - v0))
  v0 + ((x1 + x3 - x5) / (2 * x1)) • (v1 - v0) +
    ((s / x1) * Real.sqrt (upsX x1 x3 x5 / upsX x1 x2 x6)) • vcross

end Kepler.Text
