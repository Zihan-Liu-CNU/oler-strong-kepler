/-
  Lane `import-min-w1`: **closure-minimal** prelude for the TskXLLIPLS checker
  closure.  `CANDIDATES.md` §3b: the transitive import closure of these 4
  modules is *exactly* the same 2,586-module closure as the 25-module
  candidate list (source import graph, Mathlib `fc4f59e577fe`), so the
  compile floor is identical by construction.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
