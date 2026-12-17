/-
  Kepler/LP/M05/PinKit — M-05 packed LPCM decoders (lane lp-m05-pin-fleet-w1).

  The `lp-dat-fleet-w1` packed payload (`LpPackedCheck.decodePacked`) decodes
  `cols`/`rhs`/`mults` in one pass into an `LpFarkasCoreSp`.  For the M-05
  bound pins the payload is re-decoded into the `LPCM` dual form; decoding the
  whole core once per field would re-run the payload scan per column (the
  `lp.cs.getD` pattern), so this kit decodes each field with its own direct
  pass:

  * `decCsObj` — columns directly as `(objective, column)` pairs, objective
    = `ln` indicator on the contiguous `[lnStart, lnStart+lnLen)` block;
  * `decMultsI` — the (nonnegative) multipliers directly as `List Int`.

  `decRhss` is reused from `LpPackedCheck`.  Trust: definitions only, no
  axiom/sorry/native_decide; the consumer's kernel `decide` is the trust
  boundary (these decoders are part of the checked data path).
-/
module

public import Kepler.LP.LPSchema
public import Kepler.LP.Farkas.PackedCheck

@[expose] public section

set_option maxRecDepth 100000

namespace Kepler.LP.M05

open Kepler.LP

/-- Decode `k` columns directly as `(objective, column)` pairs with the
objective coefficient given by the `ln` block `[lnStart, lnStart+lnLen)`. -/
def decCsObj (Wc lnStart lnLen : Nat) (j : Nat) (s : Nat) (k : Nat) :
    List (Int × ColI) × Nat :=
  match k with
  | 0 => ([], s)
  | k + 1 =>
      let c := s % 65536
      let s1 := s / 65536
      let (es, s2) := LpPackedCheck.decEntries Wc s1 c
      let (rest, s3) := decCsObj Wc lnStart lnLen (j + 1) s2 k
      ((if lnStart ≤ j ∧ j < lnStart + lnLen then (1 : Int) else 0, es) :: rest, s3)

/-- Decode `k` unsigned multiplier fields directly as `List Int`. -/
def decMultsI (Wm : Nat) (s : Nat) (k : Nat) : List Int × Nat :=
  match k with
  | 0 => ([], s)
  | k + 1 =>
      let m := s % Wm
      let s1 := s / Wm
      let (rest, s2) := decMultsI Wm s1 k
      (Int.ofNat m :: rest, s2)

end Kepler.LP.M05
