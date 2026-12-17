/-
  Kepler.LP.StaticBridge.NodesS7.Base — Ultra-fast zero-Mathlib pure-Init
  kernel checker `nodesWheelB` for `GoodListNodesTl` on S7 archive graphs.

  Extracts cyclic triples `(u, v, w)` directly from each face of `L` in a
  single pass (zero `zip`/`drop`/`take`/`findFace`/`idxOf`/`eraseDups`) and
  verifies that for every vertex `u ≤ maxVert L`, the local dart wheel
  `{(v, w) | (u, v, w) ∈ triples}` forms a single directed cycle using only
  primitive `Nat.beq`.
-/
module

@[expose] public section

set_option Elab.async false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Kepler.LP.StaticBridge.NodesS7

/-- Extract cyclic triples `(u, v, w)` from a face (meaning dart `(u, v)` has
predecessor `(w, u)` in the face, so `nList L (u, v) = (u, w)`). -/
def faceTriplesLoop (first second : Nat) : Nat → List Nat → List (Nat × Nat × Nat)
  | prev, [] => []
  | prev, [last] => [(last, first, prev), (first, second, last)]
  | prev, cur :: next :: rest => (cur, next, prev) :: faceTriplesLoop first second cur (next :: rest)

def faceTriples : List Nat → List (Nat × Nat × Nat)
  | [] => []
  | [a] => [(a, a, a)]
  | a :: b :: rest => faceTriplesLoop a b a (b :: rest)

def allTriples : List (List Nat) → List (Nat × Nat × Nat)
  | [] => []
  | f :: fs => faceTriples f ++ allTriples fs

def maxVertTriples : List (Nat × Nat × Nat) → Nat → Nat
  | [], m => m
  | (u, _, _) :: rest, m => maxVertTriples rest (if m < u then u else m)

def filterVert (u : Nat) : List (Nat × Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (u', v, w) :: rest =>
      if Nat.beq u' u then (v, w) :: filterVert u rest
      else filterVert u rest

/-- Find and remove the first pair `(v, w)` with `v == cur`, returning `some (w, rest)`. -/
def popEdge (cur : Nat) : List (Nat × Nat) → Option (Nat × List (Nat × Nat))
  | [] => none
  | (v, w) :: rest =>
      if Nat.beq v cur then some (w, rest)
      else match popEdge cur rest with
      | none => none
      | some (w', rest') => some (w', (v, w) :: rest')

def walkCycle (target : Nat) : Nat → Nat → List (Nat × Nat) → Bool
  | 0, cur, [] => Nat.beq cur target
  | 0, _, _ :: _ => false
  | k + 1, cur, rem =>
      match popEdge cur rem with
      | none => false
      | some (nxt, rem') => walkCycle target k nxt rem'

def checkVertWheel (edges : List (Nat × Nat)) : Bool :=
  match edges with
  | [] => true
  | (v0, w0) :: rest => walkCycle v0 rest.length w0 rest

def checkAllVerts (ts : List (Nat × Nat × Nat)) : Nat → Bool
  | 0 => checkVertWheel (filterVert 0 ts)
  | n + 1 => checkVertWheel (filterVert (n + 1) ts) && checkAllVerts ts n

def nodesWheelB (L : List (List Nat)) : Bool :=
  let ts := allTriples L
  checkAllVerts ts (maxVertTriples ts 0)

theorem all_of_drop_take_step {α : Type} {p : α → Bool} {l : List α} {off n1 n2 : Nat}
    (h1 : ((l.drop off).take n1).all p = true)
    (h2 : ((l.drop (off + n1)).take n2).all p = true) :
    ((l.drop off).take (n1 + n2)).all p = true := by
  rw [List.take_add, List.all_append, h1]
  have hdd : (l.drop off).drop n1 = l.drop (off + n1) := by
    rw [List.drop_drop, Nat.add_comm]
  rw [hdd, h2]
  rfl

theorem all_of_drop_step {α : Type} {p : α → Bool} {l : List α} {off n : Nat}
    (h1 : ((l.drop off).take n).all p = true)
    (h2 : (l.drop (off + n)).all p = true) :
    (l.drop off).all p = true := by
  have hsplit : (l.drop off).take n ++ l.drop (off + n) = l.drop off := by
    have hdd : (l.drop off).drop n = l.drop (off + n) := by
      rw [List.drop_drop, Nat.add_comm]
    rw [← hdd, List.take_append_drop]
  rw [← hsplit, List.all_append, h1, h2]
  rfl

theorem all_of_drop_nil {α : Type} {p : α → Bool} {l : List α} {off : Nat}
    (hnil : l.drop off = []) : (l.drop off).all p = true := by
  rw [hnil]; rfl

end Kepler.LP.StaticBridge.NodesS7
