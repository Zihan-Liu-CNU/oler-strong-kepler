module

public import Kepler.Text.Fan.Polytope
public import Kepler.Text.Fan.Fan
public import Kepler.Text.Packing.PackingJGXZYGW
public import Kepler.Statement
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Lattice
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.SetLike.Basic
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

/-!
# Packing Core Definitions (`pack_defs.hl` & `sphere.hl`)

Core sphere-packing primitives, Voronoi cells, Rogers simplices, Marchal `mcell`
decomposition, dihedral/solid-angle functionals (`dihX`, `totalSolid`, `gammaX`),
critical edge weights, cell clusters, and `TSKAJXY_statement`.
-/

set_option maxHeartbeats 5000000

noncomputable section

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ## Support conventions -/

/-- HOL `sum S f` for a set `S` (junk on infinite sets; here `0`, same
convention as `Kepler.Geom.linCombo`, Kepler/Geom/Aff.lean:28). -/
def setSum {α : Type*} (s : Set α) (f : α → ℝ) : ℝ :=
  if h : Set.Finite s then ∑ w ∈ h.toFinset, f w else 0

/-- HOL `HD` on `real^3` lists (junk on `[]`; here `0`). -/
def hdV (ul : List V3) : V3 := ul.headD 0

/-- HOL `EL i ul` on `real^3` lists (junk out of range; here `0`). -/
def elV (ul : List V3) (i : ℕ) : V3 := ul.getD i 0

/-- HOL `REVERSE_TABLE` (pack_defs.hl:28-29), by primitive recursion. -/
def reverseTable {α : Type*} (f : ℕ → α) : ℕ → List α
  | 0 => []
  | i + 1 => f i :: reverseTable f i

/-- HOL `TABLE` (pack_defs.hl:31): `TABLE f k = REVERSE (REVERSE_TABLE f k)`. -/
def table {α : Type*} (f : ℕ → α) (k : ℕ) : List α := (reverseTable f k).reverse

/-- HOL `DROP` (pack_defs.hl:37): removes the `i`-th element
(`DROP ul 0 = TL ul`, `DROP ul (SUC i) = HD ul :: DROP (TL ul) i`).
Distinct from `List.drop`. -/
def dropIth {α : Type*} [Inhabited α] (ul : List α) : ℕ → List α
  | 0 => ul.tail
  | i + 1 => ul.headD default :: dropIth ul.tail i

/-- HOL `left_action_list` (pack_defs.hl:35):
`TABLE (\i. EL (inverse p i) ul) (LENGTH ul)`. The `Inhabited` default only
affects out-of-range indices (HOL junk), never the in-range behavior used by
the chapter (permutations of `0..LENGTH ul - 1`). -/
def leftActionList {α : Type*} [Inhabited α] (p : Equiv.Perm ℕ) (ul : List α) : List α :=
  (List.range ul.length).map fun i => ul.getD (p.symm i) default

/-- HOL Light `p permutes s`: `!x. x IN s <=> p x IN s` (with `p` a typed
permutation `Equiv.Perm ℕ`, matching flyspeck's usage `p permutes (0..k)`
together with `inverse p`). -/
def permutes (p : Equiv.Perm ℕ) (s : Set ℕ) : Prop := ∀ x, x ∈ s ↔ p x ∈ s

/-- HOL `affine_dependent S` for a set (Mathlib's `AffineIndependent` is
family-indexed; we index by the coercion `↥S`). -/
def affineDependent (S : Set V3) : Prop :=
  ¬ AffineIndependent ℝ (fun x : S => (x : V3))

/-- Flyspeck `NULLSET X`: measure zero. Rendered as `volume X = 0` in
`ℝ≥0∞`; for Lebesgue measure this entails `MeasurableSet X` by completeness. -/
def nullSet (X : Set V3) : Prop := volume X = 0

/-- HOL Light `closest_point K x` (used at sphere.hl:332):
`@y. y IN K /\ !z. z IN K ==> dist(x,y) <= dist(x,z)`. -/
def closestPoint (K : Set V3) (x : V3) : V3 :=
  Classical.epsilon fun y => y ∈ K ∧ ∀ z ∈ K, dist x y ≤ dist x z

/-! ## Sphere-chapter primitives (general/sphere.hl) -/

/-- HOL `set_of_list` (azure sets.ml:2492): `h INSERT set_of_list t`. -/
def setOfList {α : Type*} (ul : List α) : Set α := {x | x ∈ ul}

/-- HOL `initial_sublist` (sphere.hl:321): `?yl. zl = APPEND xl yl`. -/
def initialSublist (xl zl : List V3) : Prop := ∃ yl, zl = xl ++ yl

/-- HOL `voronoi_open` (sphere.hl:304; also pack1.hl:153).
NEEDS: PackingAuto1.voronoi_open — private copy, delete when PackingAuto1
lands (parallel worker owns pack1.hl). -/
private def voronoiOpen (V : Set V3) (v : V3) : Set V3 :=
  {x | ∀ w ∈ V, w ≠ v → dist x v < dist x w}

/-- HOL `voronoi_closed` (sphere.hl:307). -/
def voronoiClosed (V : Set V3) (v : V3) : Set V3 :=
  {x | ∀ w ∈ V, dist x v ≤ dist x w}

/-- HOL `voronoi_set` (sphere.hl:310): `INTERS {voronoi_closed V v | v IN W}`. -/
def voronoiSet (V W : Set V3) : Set V3 := ⋂₀ {voronoiClosed V v | v ∈ W}

/-- HOL `voronoi_list` (sphere.hl:314): `voronoi_set V (set_of_list wl)`. -/
def voronoiList (V : Set V3) (ul : List V3) : Set V3 := voronoiSet V (setOfList ul)

/-- HOL `voronoi_nondg` (sphere.hl:317). -/
def voronoiNondg (V : Set V3) (ul : List V3) : Prop :=
  ul.length < 5 ∧ setOfList ul ⊆ V ∧ affDim (voronoiList V ul) + (ul.length : ℤ) = 4

/-- HOL `barV` (sphere.hl:324): `LENGTH ul = k+1 /\ !vl. initial_sublist vl ul /\
0 < LENGTH vl ==> voronoi_nondg V vl`. -/
def barV (V : Set V3) (k : ℕ) (ul : List V3) : Prop :=
  ul.length = k + 1 ∧ ∀ vl, initialSublist vl ul ∧ 0 < vl.length → voronoiNondg V vl

/-- HOL `truncate_simplex` (sphere.hl:327): the prefix of length `j+1`,
selected by `@vl. LENGTH vl = j+1 /\ initial_sublist vl ul`. -/
def truncateSimplex (j : ℕ) (ul : List V3) : List V3 :=
  Classical.epsilon fun vl => vl.length = j + 1 ∧ initialSublist vl ul

/-- HOL `omega_list_n` (sphere.hl:331, recursive): `omega_list_n V ul 0 = HD ul`,
`omega_list_n V ul (SUC i) = closest_point (voronoi_list V
(truncate_simplex (SUC i) ul)) (omega_list_n V ul i)`. -/
def omegaListN (V : Set V3) (ul : List V3) : ℕ → V3
  | 0 => hdV ul
  | i + 1 => closestPoint (voronoiList V (truncateSimplex (i + 1) ul)) (omegaListN V ul i)

/-- HOL `omega_list` (sphere.hl:335): `omega_list_n V ul (LENGTH ul - 1)`. -/
def omegaList (V : Set V3) (ul : List V3) : V3 := omegaListN V ul (ul.length - 1)

/-- HOL `rogers` (sphere.hl:338): `convex hull (IMAGE (omega_list_n V ul)
{j | j < LENGTH ul})` — the hull of the successive closest-point projections
(the Rogers simplex of this formalization). -/
def rogers (V : Set V3) (ul : List V3) : Set V3 :=
  convexHull ℝ (omegaListN V ul '' {j : ℕ | j < ul.length})

/-- HOL `bis_le` (sphere.hl:362). -/
def bisLe (u v : V3) : Set V3 := {x | dist x u ≤ dist x v}

/-- HOL `circumcenter` (sphere.hl:369): `@v. (affine hull S) v /\
(?c. !w. S w ==> c = dist(v,w))`. -/
def circumcenter (S : Set V3) : V3 :=
  Classical.epsilon fun v =>
    v ∈ (affineSpan ℝ S : Set V3) ∧ ∃ c : ℝ, ∀ w ∈ S, c = dist v w

/-- HOL `radV` (sphere.hl:371): `@c. !w. S w ==> c = dist(circumcenter S,w)`
(the circumradius: distance from the circumcenter; `d/2` for pairs,
`0` for singletons). -/
def radV (S : Set V3) : ℝ :=
  Classical.epsilon fun c => ∀ w ∈ S, c = dist (circumcenter S) w

/-- HOL `rconesgn`-based `rcone_ge` (sphere.hl:454/456): `rconesgn sgn v w h =
{x | sgn ((x-v) dot (w-v)) (dist(x,v)*dist(w,v)*h)}`, here with `≥`. -/
def rconeGe (v w : V3) (h : ℝ) : Set V3 :=
  {x | (x - v) ⬝ᵥ (w - v) ≥ dist x v * dist w v * h}

/-- HOL `rcone_gt` (sphere.hl:454/458), with `>`. -/
def rconeGt (v w : V3) (h : ℝ) : Set V3 :=
  {x | (x - v) ⬝ᵥ (w - v) > dist x v * dist w v * h}

/-- HOL `saturated` (sphere.hl:439; pack1.hl:159). Ported in THIS wave per
docs/packing-manifest.md §3 ("not yet on Lean side — port with pack_defs
wave"); if PackingAuto1 also defines it, keep one copy at merge time. -/
def saturated (V : Set V3) : Prop := ∀ x, ∃ y ∈ V, dist x y < 2

/-- HOL `wedge_ge` (REUHADY.hl:51): `{z | 0 <= azim v0 v1 w1 z /\
azim v0 v1 w1 z <= azim v0 v1 w1 w2}` (the closed wedge; equals
`Kepler.Text.Fan.cwedge`). -/
def wedgeGe (v0 v1 w1 w2 : V3) : Set V3 :=
  {z | 0 ≤ azim v0 v1 w1 z ∧ azim v0 v1 w1 z ≤ azim v0 v1 w1 w2}

/-- HOL `hl` (pack_defs.hl:26): `radV (set_of_list ul)`; half-length for
pairs, circumradius for simplices. -/
def hl (ul : List V3) : ℝ := radV (setOfList ul)

/-! ## pack_defs.hl: the 51 definitions -/

/-- HOL `negligible_fun_p` (pack_defs.hl:18). NOTE: pack1.hl:329 carries a
duplicate; the pack_defs copy is canonical (merge-time cleanup). -/
def negligibleFunP (f : V3 → ℝ) (S : Set V3) (p : V3) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → setSum (S ∩ Metric.ball p r) f ≤ C * r ^ 2

/-- HOL `negligible_fun_0` (pack_defs.hl:20): `negligible_fun_p f S 0`. -/
def negligibleFun0 (f : V3 → ℝ) (S : Set V3) : Prop := negligibleFunP f S 0

/-- HOL `fcc_compatible` (pack_defs.hl:22). NOTE: pack1.hl:332 carries a
duplicate; the pack_defs copy is canonical. -/
def fccCompatible (f : V3 → ℝ) (S : Set V3) : Prop :=
  ∀ v ∈ S, Real.sqrt 32 ≤ volume.real ({x | ∀ w ∈ S, w ≠ v → dist x v < dist x w} : Set V3) + f v

/-- HOL `kepler_conjecture` (pack_defs.hl:24). -/
def keplerConjecture : Prop :=
  ∀ V : Set V3, Packing V ∧ saturated V →
    ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r →
      volume.real (((⋃ v ∈ V, Metric.ball v 1) ∩ Metric.ball 0 r : Set V3)) /
        volume.real (Metric.ball (0 : V3) r) ≤ Real.pi / Real.sqrt 18 + c / r

/-- HOL `mxi` (pack_defs.hl:39-44): the point at distance `sqrt 2` from
`HD ul` on the segment joining `omega_list_n V ul 2` and `omega_list_n V ul 3`
(chosen by `@` when `hl (truncate_simplex 2 ul) < sqrt 2`). -/
def mxi (V : Set V3) (ul : List V3) : V3 :=
  if Real.sqrt 2 ≤ hl (truncateSimplex 2 ul) then omegaListN V ul 2
  else
    Classical.epsilon fun p =>
      p ∈ convexHull ℝ {omegaListN V ul 2, omegaListN V ul 3} ∧
        dist p (hdV ul) = Real.sqrt 2

/-- HOL `mcell0` (pack_defs.hl:46-47): `rogers V ul DIFF ball(HD ul, sqrt 2)`
— the part of the Rogers simplex outside the `sqrt 2`-ball around its first
vertex (the "radial" annular sliver). -/
def mcell0 (V : Set V3) (ul : List V3) : Set V3 :=
  rogers V ul \ Metric.ball (hdV ul) (Real.sqrt 2)

/-- HOL `mcell1` (pack_defs.hl:49-55): for `sqrt 2 <= hl ul`, the Rogers
simplex inside `cball(HD ul, sqrt 2)` minus the strict radial cone towards
`HD (TL ul)` scaled by `hl (truncate_simplex 1 ul)/sqrt 2`; empty otherwise. -/
def mcell1 (V : Set V3) (ul : List V3) : Set V3 :=
  if Real.sqrt 2 ≤ hl ul then
    (rogers V ul ∩ Metric.closedBall (hdV ul) (Real.sqrt 2)) \
      rconeGt (hdV ul) (hdV ul.tail) (hl (truncateSimplex 1 ul) / Real.sqrt 2)
  else ∅

/-- HOL `mcell2` (pack_defs.hl:57-64): for `hl (truncate_simplex 1 ul) < sqrt 2`
and `sqrt 2 <= hl ul`, the edge cell along `{HD ul, HD (TL ul)}` cut by the two
mutual `rcone_ge`s at `a = hl (truncate_simplex 1 ul)/sqrt 2` and the wedge
`aff_ge {HD ul, HD (TL ul)} {mxi V ul, omega_list_n V ul 3}`; empty otherwise. -/
def mcell2 (V : Set V3) (ul : List V3) : Set V3 :=
  if hl (truncateSimplex 1 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul then
    let a := hl (truncateSimplex 1 ul) / Real.sqrt 2
    (rconeGe (hdV ul) (hdV ul.tail) a ∩ rconeGe (hdV ul.tail) (hdV ul) a) ∩
      affGe {hdV ul, hdV ul.tail} {mxi V ul, omegaListN V ul 3}
  else ∅

/-- HOL `mcell3` (pack_defs.hl:66-69): for `hl (truncate_simplex 2 ul) < sqrt 2`
and `sqrt 2 <= hl ul`, the convex hull of the first three points together with
`mxi V ul`; empty otherwise. -/
def mcell3 (V : Set V3) (ul : List V3) : Set V3 :=
  if hl (truncateSimplex 2 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul then
    convexHull ℝ (setOfList (truncateSimplex 2 ul) ∪ {mxi V ul})
  else ∅

/-- HOL `mcell4` (pack_defs.hl:71-74): for `hl ul < sqrt 2`, the convex hull
of all four points (the Delaunay tetrahedron itself); empty otherwise. -/
def mcell4 (V : Set V3) (ul : List V3) : Set V3 :=
  if hl ul < Real.sqrt 2 then convexHull ℝ (setOfList ul) else ∅

/-- HOL `mcell` (pack_defs.hl:76-78): dispatch on `i` (anything `> 3` gives
`mcell4`). -/
def mcell (i : ℕ) (V : Set V3) (ul : List V3) : Set V3 :=
  if i = 0 then mcell0 V ul
  else if i = 1 then mcell1 V ul
  else if i = 2 then mcell2 V ul
  else if i = 3 then mcell3 V ul
  else mcell4 V ul

/-- HOL `mcell_set` (pack_defs.hl:80-81): all Marchal cells over `barV V 3`
lists. -/
def mcellSet (V : Set V3) : Set (Set V3) :=
  {X | ∃ i ul, X = mcell i V ul ∧ barV V 3 ul}

/-- HOL `cell_params` (pack_defs.hl:84-85): `@(k,ul). k <= 4 /\ ul IN barV V 3
/\ X = mcell k V ul`. -/
def cellParams (V : Set V3) (X : Set V3) : ℕ × List V3 :=
  Classical.epsilon fun p => p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2

/-- HOL `VX` (pack_defs.hl:87-94): the vertices of cell `X` — the first
`k` points of the parameter list (empty for null cells and `k = 0`). -/
def VX (V : Set V3) (X : Set V3) : Set V3 :=
  if nullSet X then ∅
  else
    let p := cellParams V X
    if p.1 = 0 then ∅ else setOfList (truncateSimplex (p.1 - 1) p.2)

/-- HOL `edgeX` (pack_defs.hl:96): `{ {u,v} | VX V X u /\ VX V X v /\ u ≠ v }`. -/
def edgeX (V : Set V3) (X : Set V3) : Set (Set V3) :=
  {e | ∃ u v : V3, e = {u, v} ∧ u ∈ VX V X ∧ v ∈ VX V X ∧ u ≠ v}

/-- HOL `total_solid` (pack_defs.hl:98): `sum (VX V X) (\x. sol x X)`. -/
def totalSolid (V : Set V3) (X : Set V3) : ℝ := setSum (VX V X) fun x => sol x X

/-- HOL `dihu2` (pack_defs.hl:106-107): the dihedral across edge `{u0,u1}`
at the `mxi` level. -/
def dihu2 (V : Set V3) (ul : List V3) : ℝ :=
  dihV (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3)

/-- HOL `dihu3` (pack_defs.hl:109-110): the dihedral across edge `{u0,u1}`
between `EL 2 ul` and `mxi`. -/
def dihu3 (V : Set V3) (ul : List V3) : ℝ :=
  dihV (elV ul 0) (elV ul 1) (elV ul 2) (mxi V ul)

/-- HOL `dihu4` (pack_defs.hl:112-113): the plain tetrahedral dihedral. -/
def dihu4 (ul : List V3) : ℝ :=
  dihV (elV ul 0) (elV ul 1) (elV ul 2) (elV ul 3)

/-- HOL `cell_params_d` (pack_defs.hl:115-117): like `cell_params` but the
witness list must also have `vl` as an initial sublist. -/
def cellParamsD (V : Set V3) (X : Set V3) (vl : List V3) : ℕ × List V3 :=
  Classical.epsilon fun p =>
    p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2 ∧ initialSublist vl p.2

/-- HOL `dihX` (pack_defs.hl:119-125): the dihedral angle of cell `X` across
the oriented edge `(v0, v1)`, read off from `cell_params_d` at `k = 2,3,4`
(`0` for null cells and `k ≤ 1`). -/
def dihX (V : Set V3) (X : Set V3) (p : V3 × V3) : ℝ :=
  if nullSet X then 0
  else
    let q := cellParamsD V X [p.1, p.2]
    if q.1 = 2 then dihu2 V q.2
    else if q.1 = 3 then dihu3 V q.2
    else if q.1 = 4 then dihu4 q.2
    else 0

/-- HOL `sol0` (pack_defs.hl:128): the regular-tetrahedron solid angle. -/
def sol0 : ℝ := 3 * Real.arccos (1 / 3) - Real.pi

/-- HOL `tau0` (pack_defs.hl:129). -/
def tau0 : ℝ := 4 * Real.pi - 20 * sol0

/-- HOL `mm1` (pack_defs.hl:130). -/
def mm1 : ℝ := sol0 * Real.sqrt 8 / tau0

/-- HOL `mm2` (pack_defs.hl:131). -/
def mm2 : ℝ := (6 * sol0 - Real.pi) * Real.sqrt 2 / (6 * tau0)

/-- HOL `hplus` (pack_defs.hl:132). -/
def hplus : ℝ := 1.3254

/-- HOL `marchal_quartic` (sphere.hl:519; the commented draft at
pack_defs.hl:134-138 differs — this ACTIVE version is ported). -/
def marchalQuartic (h : ℝ) : ℝ :=
  (Real.sqrt 2 - h) * (h - hplus) * (9 * h ^ 2 - 17 * h + 3) /
    ((Real.sqrt 2 - 1) * 5 * (hplus - 1))

/-- HOL `gammaX` (pack_defs.hl:143-145): the weighted cell deficit
`vol X - (2 mm1/pi) total_solid + (8 mm2/pi) sum over edges`. The HL
pattern-lambda `\{u,v}. ...` is rendered by `Classical.epsilon` on the
unfolding `e = {u,v}` (HOL's own pattern abstraction is a choice; the
chapter proves the value order-independent). -/
def gammaX (V : Set V3) (X : Set V3) (f : ℝ → ℝ) : ℝ :=
  volume.real X - (2 * mm1 / Real.pi) * totalSolid V X +
    (8 * mm2 / Real.pi) *
      setSum (edgeX V X) fun e =>
        if e ∈ edgeX V X then
          let q := Classical.epsilon fun r : V3 × V3 => e = {r.1, r.2}
          dihX V X (q.1, q.2) * f (hl [q.1, q.2])
        else 0

/-- HOL `h0` (pack_defs.hl:147). -/
def h0 : ℝ := 1.26

/-- HOL `lfun` (pack_defs.hl:149). -/
def lfun (h : ℝ) : ℝ := (h0 - h) / (h0 - 1)

/-- HOL `lmfun` (pack_defs.hl:151): `lfun` cut off at `h0`. -/
def lmfun (h : ℝ) : ℝ := if h ≤ h0 then (h0 - h) / (h0 - 1) else 0

/-- HOL `hminus` (pack_defs.hl:153): `@x. 1.2 <= x /\ x < 1.3 /\
marchal_quartic x = lmfun x`. -/
def hminus : ℝ :=
  Classical.epsilon fun x => 1.2 ≤ x ∧ x < 1.3 ∧ marchalQuartic x = lmfun x

/-- HOL `critical_edgeX` (pack_defs.hl:155-157): edges with length in
`[hminus, hplus]`. -/
def criticalEdgeX (V : Set V3) (X : Set V3) : Set (Set V3) :=
  {e | ∃ u v : V3, e = {u, v} ∧ e ∈ edgeX V X ∧
    hminus ≤ hl [u, v] ∧ hl [u, v] ≤ hplus}

/-- HOL `subcritical_edgeX` (pack_defs.hl:159-160): edges shorter than
`hminus`. -/
def subcriticalEdgeX (V : Set V3) (X : Set V3) : Set (Set V3) :=
  {e | ∃ u v : V3, e = {u, v} ∧ e ∈ edgeX V X ∧ hl [u, v] < hminus}

/-- HOL `critical_weight` (pack_defs.hl:162-163): `1/CARD(critical_edgeX)`. -/
def criticalWeight (V : Set V3) (X : Set V3) : ℝ :=
  1 / (Nat.card (criticalEdgeX V X) : ℝ)

/-- HOL `bump` (pack_defs.hl:165). -/
def bump (h : ℝ) : ℝ :=
  0.005 * (1 - (h - h0) ^ 2 / (hplus - h0) ^ 2)

/-- HOL `critical_edge_y` (pack_defs.hl:167). -/
def criticalEdgeY (y : ℝ) : Prop := 2 * hminus ≤ y ∧ y ≤ 2 * hplus

/-- HOL `wtcount3_y` (pack_defs.hl:169-172). -/
def wtcount3Y (y1 y2 y3 : ℝ) : ℕ :=
  (if criticalEdgeY y1 then 1 else 0) +
    (if criticalEdgeY y2 then 1 else 0) +
    (if criticalEdgeY y3 then 1 else 0)

/-- HOL `wtcount6_y` (pack_defs.hl:174-175). -/
def wtcount6Y (y1 y2 y3 y4 y5 y6 : ℝ) : ℕ :=
  wtcount3Y y1 y2 y3 + wtcount3Y y4 y5 y6

/-- HOL `cell_cluster` (pack_defs.hl:177-178): all cells having `e` as a
critical edge. -/
def cellCluster (V : Set V3) (e : Set V3) : Set (Set V3) :=
  {X | e ∈ criticalEdgeX V X ∧ X ∈ mcellSet V}

/-- HOL `beta_bump_v1` (pack_defs.hl:180-187): the bump correction
`bump (radV e) - bump (radV e')` on the critical-edge pair `(e, e')` of a
cell whose other edges are subcritical. -/
def betaBumpV1 (V : Set V3) (e : Set V3) (X : Set V3) : ℝ :=
  let e' := VX V X \ e
  if X ∈ mcellSet V ∧ ¬nullSet X ∧ e ∈ criticalEdgeX V X ∧
      e' ∈ criticalEdgeX V X ∧
      ∀ f ∈ edgeX V X, f = e ∨ f = e' ∨ f ∈ subcriticalEdgeX V X then
    bump (radV e) - bump (radV e')
  else 0

/-- HOL `cluster_gamma` (pack_defs.hl:189-190). -/
def clusterGamma (V : Set V3) (e : Set V3) (Z : Set (Set V3)) : ℝ :=
  setSum Z fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V e X

/-- HOL `cell_cluster_inequality` (pack_defs.hl:192-193). -/
def cellClusterInequality (V : Set V3) : Prop :=
  ∀ e : Set V3, 0 ≤ clusterGamma V e (cellCluster V e)

/-- HOL `lmfun_inequality` (pack_defs.hl:195-197). -/
def lmfunInequality (V : Set V3) : Prop :=
  ∀ u ∈ V, setSum {v | v ∈ V ∧ v ≠ u ∧ dist u v ≤ 2 * h0}
      (fun v => lmfun (hl [u, v])) ≤ 12

/-- HOL `ball_annulus` (pack_defs.hl:199-200). -/
def ballAnnulus : Set V3 := Metric.closedBall 0 (2 * h0) \ Metric.ball 0 2

/-- HOL `local_annulus_inequality` (pack_defs.hl:202-203). -/
def localAnnulusInequality (V : Set V3) : Prop :=
  setSum V (fun v => lmfun (hl [0, v])) ≤ 12


/-- HOL `TSKAJXY_statement` (pack_concl.hl:224-231, a `new_definition` of a
proposition). -/
def TSKAJXY_statement : Prop :=
  ∀ (V : Set V3) (X : Set V3), saturated V → Packing V → X ∈ mcellSet V →
    criticalEdgeX V X = ∅ → gammaX V X lmfun ≥ 0

end Kepler.Text
