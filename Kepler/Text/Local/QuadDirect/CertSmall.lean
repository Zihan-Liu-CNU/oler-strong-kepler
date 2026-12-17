/-
Zero-Mathlib Flat56 small certificates (std3 + low-diag mono + parabolic num1).
STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Text.Local.QuadDirect.CertCore`.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Text.Local.QuadDirect.CertCore

@[expose] public section

namespace Kepler.Text.Local.QuadDirect

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 vec6)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-! ## `clean_y4_std3` (96 evals) -/
noncomputable def clean_y4_std3_b3 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
noncomputable def clean_y4_std3_t3 : LpTreeL2Plus := .bisect 2 ⟨(213 : Int), 99⟩ (.concaveSplit 3 0 [] (.quad 0 []) (.monoPin 4 false 0 [] (.k2t 0 []))) (.monoPin 4 false 0 [] (.concaveSplit 3 0 [] (.k2t 0 []) (.k2t 0 [])))
private theorem clean_y4_std3_c3 : checkLpTreeFlat56 [mkCleanY4] none [] clean_y4_std3_b3 clean_y4_std3_t3 = true := by decide +kernel
noncomputable def clean_y4_std3_b4 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
noncomputable def clean_y4_std3_t4 : LpTreeL2Plus := .concaveSplit 3 0 [] (.monoPin 4 false 0 [] (.monoPin 5 false 0 [] (.k2t 0 []))) (.monoPin 4 false 0 [] (.monoPin 5 false 0 [] (.bisect 2 ⟨(213 : Int), 99⟩ (.k2t 0 []) (.k2t 0 []))))
private theorem clean_y4_std3_c4 : checkLpTreeFlat56 [mkCleanY4] none [] clean_y4_std3_b4 clean_y4_std3_t4 = true := by decide +kernel
noncomputable def clean_y4_std3_b2 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
noncomputable def clean_y4_std3_t2 : LpTreeL2Plus := .bisect 3 ⟨(113 : Int), 49⟩ clean_y4_std3_t3 clean_y4_std3_t4
private theorem clean_y4_std3_c2 : checkLpTreeFlat56 [mkCleanY4] none [] clean_y4_std3_b2 clean_y4_std3_t2 = true :=
  checkLpTreeFlat56_bisect_eq clean_y4_std3_b3 clean_y4_std3_b4 (by decide +kernel) clean_y4_std3_c3 clean_y4_std3_c4
noncomputable def clean_y4_std3_b7 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(239 : Int), 99⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ }
noncomputable def clean_y4_std3_t7 : LpTreeL2Plus := .concaveSplit 3 0 [] (.k2t 0 []) (.monoPin 4 false 0 [] (.monoPin 5 false 0 [] (.k2t 0 [])))
private theorem clean_y4_std3_c7 : checkLpTreeFlat56 [mkCleanY4] none [] clean_y4_std3_b7 clean_y4_std3_t7 = true := by decide +kernel
noncomputable def clean_y4_std3_b8 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(239 : Int), 99⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
noncomputable def clean_y4_std3_t8 : LpTreeL2Plus := .bisect 5 ⟨(113 : Int), 49⟩ (.concaveSplit 3 0 [] (.k2t 0 []) (.quad 0 [])) (.monoPin 5 false 0 [] (.concaveSplit 3 0 [] (.k2t 0 []) (.k2t 0 [])))
private theorem clean_y4_std3_c8 : checkLpTreeFlat56 [mkCleanY4] none [] clean_y4_std3_b8 clean_y4_std3_t8 = true := by decide +kernel
noncomputable def clean_y4_std3_b6 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(239 : Int), 99⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
noncomputable def clean_y4_std3_t6 : LpTreeL2Plus := .bisect 4 ⟨(113 : Int), 49⟩ clean_y4_std3_t7 clean_y4_std3_t8
private theorem clean_y4_std3_c6 : checkLpTreeFlat56 [mkCleanY4] none [] clean_y4_std3_b6 clean_y4_std3_t6 = true :=
  checkLpTreeFlat56_bisect_eq clean_y4_std3_b7 clean_y4_std3_b8 (by decide +kernel) clean_y4_std3_c7 clean_y4_std3_c8
noncomputable def clean_y4_std3_b10 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(239 : Int), 99⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ }
noncomputable def clean_y4_std3_t10 : LpTreeL2Plus := .monoPin 5 false 0 [] (.concaveSplit 3 0 [] (.k2t 0 []) (.monoPin 4 false 0 [] (.bisect 0 ⟨(113 : Int), 49⟩ (.k2t 0 []) (.k2t 0 []))))
private theorem clean_y4_std3_c10 : checkLpTreeFlat56 [mkCleanY4] none [] clean_y4_std3_b10 clean_y4_std3_t10 = true := by decide +kernel
noncomputable def clean_y4_std3_b11 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(239 : Int), 99⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
noncomputable def clean_y4_std3_t11 : LpTreeL2Plus := .monoPin 5 false 0 [] (.concaveSplit 3 0 [] (.k2t 0 []) (.monoPin 4 false 0 [] (.k2t 0 [])))
private theorem clean_y4_std3_c11 : checkLpTreeFlat56 [mkCleanY4] none [] clean_y4_std3_b11 clean_y4_std3_t11 = true := by decide +kernel
noncomputable def clean_y4_std3_b9 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(239 : Int), 99⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
noncomputable def clean_y4_std3_t9 : LpTreeL2Plus := .bisect 5 ⟨(113 : Int), 49⟩ clean_y4_std3_t10 clean_y4_std3_t11
private theorem clean_y4_std3_c9 : checkLpTreeFlat56 [mkCleanY4] none [] clean_y4_std3_b9 clean_y4_std3_t9 = true :=
  checkLpTreeFlat56_bisect_eq clean_y4_std3_b10 clean_y4_std3_b11 (by decide +kernel) clean_y4_std3_c10 clean_y4_std3_c11
noncomputable def clean_y4_std3_b5 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
noncomputable def clean_y4_std3_t5 : LpTreeL2Plus := .bisect 1 ⟨(239 : Int), 99⟩ clean_y4_std3_t6 clean_y4_std3_t9
private theorem clean_y4_std3_c5 : checkLpTreeFlat56 [mkCleanY4] none [] clean_y4_std3_b5 clean_y4_std3_t5 = true :=
  checkLpTreeFlat56_bisect_eq clean_y4_std3_b6 clean_y4_std3_b9 (by decide +kernel) clean_y4_std3_c6 clean_y4_std3_c9
noncomputable def clean_y4_std3_b1 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
noncomputable def clean_y4_std3_t1 : LpTreeL2Plus := .bisect 1 ⟨(113 : Int), 49⟩ clean_y4_std3_t2 clean_y4_std3_t5
private theorem clean_y4_std3_c1 : checkLpTreeFlat56 [mkCleanY4] none [] clean_y4_std3_b1 clean_y4_std3_t1 = true :=
  checkLpTreeFlat56_bisect_eq clean_y4_std3_b2 clean_y4_std3_b5 (by decide +kernel) clean_y4_std3_c2 clean_y4_std3_c5
noncomputable def clean_y4_std3_b15 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(239 : Int), 99⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ }
noncomputable def clean_y4_std3_t15 : LpTreeL2Plus := .concaveSplit 3 0 [] (.k2t 0 []) (.monoPin 4 false 0 [] (.monoPin 5 false 0 [] (.k2t 0 [])))
private theorem clean_y4_std3_c15 : checkLpTreeFlat56 [mkCleanY4] none [] clean_y4_std3_b15 clean_y4_std3_t15 = true := by decide +kernel
noncomputable def clean_y4_std3_b16 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(239 : Int), 99⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
noncomputable def clean_y4_std3_t16 : LpTreeL2Plus := .bisect 4 ⟨(113 : Int), 49⟩ (.concaveSplit 3 0 [] (.k2t 0 []) (.quad 0 [])) (.monoPin 4 false 0 [] (.concaveSplit 3 0 [] (.k2t 0 []) (.k2t 0 [])))
private theorem clean_y4_std3_c16 : checkLpTreeFlat56 [mkCleanY4] none [] clean_y4_std3_b16 clean_y4_std3_t16 = true := by decide +kernel
noncomputable def clean_y4_std3_b14 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(239 : Int), 99⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
noncomputable def clean_y4_std3_t14 : LpTreeL2Plus := .bisect 5 ⟨(113 : Int), 49⟩ clean_y4_std3_t15 clean_y4_std3_t16
private theorem clean_y4_std3_c14 : checkLpTreeFlat56 [mkCleanY4] none [] clean_y4_std3_b14 clean_y4_std3_t14 = true :=
  checkLpTreeFlat56_bisect_eq clean_y4_std3_b15 clean_y4_std3_b16 (by decide +kernel) clean_y4_std3_c15 clean_y4_std3_c16
noncomputable def clean_y4_std3_b18 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(239 : Int), 99⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ }
noncomputable def clean_y4_std3_t18 : LpTreeL2Plus := .monoPin 4 false 0 [] (.concaveSplit 3 0 [] (.k2t 0 []) (.monoPin 5 false 0 [] (.bisect 0 ⟨(113 : Int), 49⟩ (.k2t 0 []) (.k2t 0 []))))
private theorem clean_y4_std3_c18 : checkLpTreeFlat56 [mkCleanY4] none [] clean_y4_std3_b18 clean_y4_std3_t18 = true := by decide +kernel
noncomputable def clean_y4_std3_b19 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(239 : Int), 99⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
noncomputable def clean_y4_std3_t19 : LpTreeL2Plus := .monoPin 4 false 0 [] (.concaveSplit 3 0 [] (.k2t 0 []) (.monoPin 5 false 0 [] (.k2t 0 [])))
private theorem clean_y4_std3_c19 : checkLpTreeFlat56 [mkCleanY4] none [] clean_y4_std3_b19 clean_y4_std3_t19 = true := by decide +kernel
noncomputable def clean_y4_std3_b17 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(239 : Int), 99⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
noncomputable def clean_y4_std3_t17 : LpTreeL2Plus := .bisect 4 ⟨(113 : Int), 49⟩ clean_y4_std3_t18 clean_y4_std3_t19
private theorem clean_y4_std3_c17 : checkLpTreeFlat56 [mkCleanY4] none [] clean_y4_std3_b17 clean_y4_std3_t17 = true :=
  checkLpTreeFlat56_bisect_eq clean_y4_std3_b18 clean_y4_std3_b19 (by decide +kernel) clean_y4_std3_c18 clean_y4_std3_c19
noncomputable def clean_y4_std3_b13 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
noncomputable def clean_y4_std3_t13 : LpTreeL2Plus := .bisect 2 ⟨(239 : Int), 99⟩ clean_y4_std3_t14 clean_y4_std3_t17
private theorem clean_y4_std3_c13 : checkLpTreeFlat56 [mkCleanY4] none [] clean_y4_std3_b13 clean_y4_std3_t13 = true :=
  checkLpTreeFlat56_bisect_eq clean_y4_std3_b14 clean_y4_std3_b17 (by decide +kernel) clean_y4_std3_c14 clean_y4_std3_c17
noncomputable def clean_y4_std3_b23 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ }
noncomputable def clean_y4_std3_t23 : LpTreeL2Plus := .concaveSplit 3 0 [] (.dualChol 0 [] (vec6Nat 772879 1000000 1000000 0 291600 291600)) (.monoPin 4 false 0 [] (.monoPin 5 false 0 [] (.bisect 2 ⟨(239 : Int), 99⟩ (.k2t 0 []) (.bisect 1 ⟨(239 : Int), 99⟩ (.k2t 0 []) (.k2t 0 [])))))
private theorem clean_y4_std3_c23 : checkLpTreeFlat56 [mkCleanY4] none [] clean_y4_std3_b23 clean_y4_std3_t23 = true := by decide +kernel
noncomputable def clean_y4_std3_b24 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ }
noncomputable def clean_y4_std3_t24 : LpTreeL2Plus := .bisect 2 ⟨(239 : Int), 99⟩ (.monoPin 4 false 0 [] (.k2t 0 [])) (.monoPin 4 false 0 [] (.monoPin 5 false 0 [] (.k2t 0 [])))
private theorem clean_y4_std3_c24 : checkLpTreeFlat56 [mkCleanY4] none [] clean_y4_std3_b24 clean_y4_std3_t24 = true := by decide +kernel
noncomputable def clean_y4_std3_b22 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ }
noncomputable def clean_y4_std3_t22 : LpTreeL2Plus := .bisect 5 ⟨(113 : Int), 49⟩ clean_y4_std3_t23 clean_y4_std3_t24
private theorem clean_y4_std3_c22 : checkLpTreeFlat56 [mkCleanY4] none [] clean_y4_std3_b22 clean_y4_std3_t22 = true :=
  checkLpTreeFlat56_bisect_eq clean_y4_std3_b23 clean_y4_std3_b24 (by decide +kernel) clean_y4_std3_c23 clean_y4_std3_c24
noncomputable def clean_y4_std3_b25 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
noncomputable def clean_y4_std3_t25 : LpTreeL2Plus := .bisect 5 ⟨(113 : Int), 49⟩ (.bisect 1 ⟨(239 : Int), 99⟩ (.monoPin 4 false 0 [] (.k2t 0 [])) (.monoPin 4 false 0 [] (.monoPin 5 false 0 [] (.k2t 0 [])))) (.bisect 3 ⟨(113 : Int), 49⟩ (.k2t 0 []) (.monoPin 4 false 0 [] (.k2t 0 [])))
private theorem clean_y4_std3_c25 : checkLpTreeFlat56 [mkCleanY4] none [] clean_y4_std3_b25 clean_y4_std3_t25 = true := by decide +kernel
noncomputable def clean_y4_std3_b21 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
noncomputable def clean_y4_std3_t21 : LpTreeL2Plus := .bisect 4 ⟨(113 : Int), 49⟩ clean_y4_std3_t22 clean_y4_std3_t25
private theorem clean_y4_std3_c21 : checkLpTreeFlat56 [mkCleanY4] none [] clean_y4_std3_b21 clean_y4_std3_t21 = true :=
  checkLpTreeFlat56_bisect_eq clean_y4_std3_b22 clean_y4_std3_b25 (by decide +kernel) clean_y4_std3_c22 clean_y4_std3_c25
noncomputable def clean_y4_std3_b27 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ }
noncomputable def clean_y4_std3_t27 : LpTreeL2Plus := .bisect 5 ⟨(113 : Int), 49⟩ (.concaveSplit 3 0 [] (.k2t 0 []) (.monoPin 4 false 0 [] (.monoPin 5 false 0 [] (.k2t 0 [])))) (.monoPin 5 false 0 [] (.concaveSplit 3 0 [] (.k2t 0 []) (.k2t 0 [])))
private theorem clean_y4_std3_c27 : checkLpTreeFlat56 [mkCleanY4] none [] clean_y4_std3_b27 clean_y4_std3_t27 = true := by decide +kernel
noncomputable def clean_y4_std3_b28 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
noncomputable def clean_y4_std3_t28 : LpTreeL2Plus := .monoPin 4 false 0 [] (.bisect 5 ⟨(113 : Int), 49⟩ (.concaveSplit 3 0 [] (.k2t 0 []) (.k2t 0 [])) (.k2t 0 []))
private theorem clean_y4_std3_c28 : checkLpTreeFlat56 [mkCleanY4] none [] clean_y4_std3_b28 clean_y4_std3_t28 = true := by decide +kernel
noncomputable def clean_y4_std3_b26 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
noncomputable def clean_y4_std3_t26 : LpTreeL2Plus := .bisect 4 ⟨(113 : Int), 49⟩ clean_y4_std3_t27 clean_y4_std3_t28
private theorem clean_y4_std3_c26 : checkLpTreeFlat56 [mkCleanY4] none [] clean_y4_std3_b26 clean_y4_std3_t26 = true :=
  checkLpTreeFlat56_bisect_eq clean_y4_std3_b27 clean_y4_std3_b28 (by decide +kernel) clean_y4_std3_c27 clean_y4_std3_c28
noncomputable def clean_y4_std3_b20 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
noncomputable def clean_y4_std3_t20 : LpTreeL2Plus := .bisect 0 ⟨(113 : Int), 49⟩ clean_y4_std3_t21 clean_y4_std3_t26
private theorem clean_y4_std3_c20 : checkLpTreeFlat56 [mkCleanY4] none [] clean_y4_std3_b20 clean_y4_std3_t20 = true :=
  checkLpTreeFlat56_bisect_eq clean_y4_std3_b21 clean_y4_std3_b26 (by decide +kernel) clean_y4_std3_c21 clean_y4_std3_c26
noncomputable def clean_y4_std3_b12 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
noncomputable def clean_y4_std3_t12 : LpTreeL2Plus := .bisect 1 ⟨(113 : Int), 49⟩ clean_y4_std3_t13 clean_y4_std3_t20
private theorem clean_y4_std3_c12 : checkLpTreeFlat56 [mkCleanY4] none [] clean_y4_std3_b12 clean_y4_std3_t12 = true :=
  checkLpTreeFlat56_bisect_eq clean_y4_std3_b13 clean_y4_std3_b20 (by decide +kernel) clean_y4_std3_c13 clean_y4_std3_c20
noncomputable def box_clean_y4_std3 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
noncomputable def tree_clean_y4_std3 : LpTreeL2Plus := .bisect 2 ⟨(113 : Int), 49⟩ clean_y4_std3_t1 clean_y4_std3_t12
theorem cert_clean_y4_std3 : checkLpTreeFlat56 [mkCleanY4] none [] box_clean_y4_std3 tree_clean_y4_std3 = true :=
  checkLpTreeFlat56_bisect_eq clean_y4_std3_b1 clean_y4_std3_b12 (by decide +kernel) clean_y4_std3_c1 clean_y4_std3_c12

/-! ## `dirty_y1_std3` (28 evals) -/
noncomputable def dirty_y1_std3_b2 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ }
noncomputable def dirty_y1_std3_t2 : LpTreeL2Plus := .bisect 2 ⟨(113 : Int), 49⟩ (.bisect 0 ⟨(213 : Int), 99⟩ (.bisect 1 ⟨(213 : Int), 99⟩ (.k2t 0 [⟨(12031134332763 : Int), 999999999999⟩, ⟨(12031134336463 : Int), 999999999999⟩, ⟨(10851695659999 : Int), 999999999999⟩, ⟨(655242489577 : Int), 49999999999⟩]) (.k2t 0 [⟨(12368760860581 : Int), 999999999999⟩, ⟨(494750434589 : Int), 39999999999⟩, ⟨(11160501113997 : Int), 999999999999⟩, ⟨(6734532378729 : Int), 499999999999⟩])) (.bisect 1 ⟨(213 : Int), 99⟩ (.k2t 0 [⟨(618438043029 : Int), 49999999999⟩, ⟨(6184380432363 : Int), 499999999999⟩, ⟨(1395061807537 : Int), 124999999999⟩, ⟨(13469070270729 : Int), 999999999999⟩]) (.k2t 0 [⟨(1593203704797 : Int), 124999999999⟩, ⟨(6372814821497 : Int), 499999999999⟩, ⟨(11510154686657 : Int), 999999999999⟩, ⟨(2774299832141 : Int), 199999999999⟩]))) (.bisect 0 ⟨(213 : Int), 99⟩ (.bisect 1 ⟨(213 : Int), 99⟩ (.k2t 0 [⟨(12468497579059 : Int), 999999999999⟩, ⟨(12468497583751 : Int), 999999999999⟩, ⟨(5684079772313 : Int), 499999999999⟩, ⟨(13479310532961 : Int), 999999999999⟩]) (.k2t 0 [⟨(3223980331151 : Int), 249999999999⟩, ⟨(12895921329809 : Int), 999999999999⟩, ⟨(5881222197747 : Int), 499999999999⟩, ⟨(13937520425063 : Int), 999999999999⟩])) (.bisect 1 ⟨(213 : Int), 99⟩ (.k2t 0 [⟨(3223980331151 : Int), 249999999999⟩, ⟨(12895921329809 : Int), 999999999999⟩, ⟨(11762437261581 : Int), 999999999999⟩, ⟨(13937526445661 : Int), 999999999999⟩]) (.k2t 0 [⟨(13355632500963 : Int), 999999999999⟩, ⟨(3338908126677 : Int), 249999999999⟩, ⟨(12190316644417 : Int), 999999999999⟩, ⟨(7213563946917 : Int), 499999999999⟩])))
private theorem dirty_y1_std3_c2 : checkLpTreeFlat56 [mkDirtyY1] none [(1, 2)] dirty_y1_std3_b2 dirty_y1_std3_t2 = true := by decide +kernel
noncomputable def dirty_y1_std3_b3 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ }
noncomputable def dirty_y1_std3_t3 : LpTreeL2Plus := .bisect 2 ⟨(113 : Int), 49⟩ (.bisect 0 ⟨(213 : Int), 99⟩ (.bisect 2 ⟨(213 : Int), 99⟩ (.symPrune 1 2) (.k2t 0 [⟨(6447960662301 : Int), 499999999999⟩, ⟨(12895921329811 : Int), 999999999999⟩, ⟨(2940472591597 : Int), 249999999999⟩, ⟨(6968993987033 : Int), 499999999999⟩])) (.bisect 2 ⟨(213 : Int), 99⟩ (.symPrune 1 2) (.k2t 0 [⟨(13355632500961 : Int), 999999999999⟩, ⟨(1335563250671 : Int), 99999999999⟩, ⟨(1218976685159 : Int), 99999999999⟩, ⟨(14427592427709 : Int), 999999999999⟩]))) (.bisect 0 ⟨(213 : Int), 99⟩ (.bisect 1 ⟨(239 : Int), 99⟩ (.k2t 0 [⟨(3308370767093 : Int), 249999999999⟩, ⟨(13233483074161 : Int), 999999999999⟩, ⟨(12063960656989 : Int), 999999999999⟩, ⟨(572309009767 : Int), 39999999999⟩]) (.k2t 1 [⟨(841890619497 : Int), 62499999999⟩, ⟨(2694049983683 : Int), 199999999999⟩, ⟨(6130330556097 : Int), 499999999999⟩, ⟨(1457983040533 : Int), 99999999999⟩])) (.bisect 1 ⟨(239 : Int), 99⟩ (.k2t 0 [⟨(13729342967899 : Int), 999999999999⟩, ⟨(6864671487129 : Int), 499999999999⟩, ⟨(2505903723667 : Int), 199999999999⟩, ⟨(2966485327987 : Int), 199999999999⟩]) (.k2t 0 [⟨(14006924793779 : Int), 999999999999⟩, ⟨(14006924800841 : Int), 999999999999⟩, ⟨(6384484999353 : Int), 499999999999⟩, ⟨(946501142631 : Int), 62499999999⟩])))
private theorem dirty_y1_std3_c3 : checkLpTreeFlat56 [mkDirtyY1] none [(1, 2)] dirty_y1_std3_b3 dirty_y1_std3_t3 = true := by decide +kernel
noncomputable def dirty_y1_std3_b1 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ }
noncomputable def dirty_y1_std3_t1 : LpTreeL2Plus := .bisect 1 ⟨(113 : Int), 49⟩ dirty_y1_std3_t2 dirty_y1_std3_t3
private theorem dirty_y1_std3_c1 : checkLpTreeFlat56 [mkDirtyY1] none [(1, 2)] dirty_y1_std3_b1 dirty_y1_std3_t1 = true :=
  checkLpTreeFlat56_bisect_eq dirty_y1_std3_b2 dirty_y1_std3_b3 (by decide +kernel) dirty_y1_std3_c2 dirty_y1_std3_c3
noncomputable def dirty_y1_std3_b5 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ }
noncomputable def dirty_y1_std3_t5 : LpTreeL2Plus := .bisect 2 ⟨(113 : Int), 49⟩ (.bisect 0 ⟨(239 : Int), 99⟩ (.bisect 1 ⟨(213 : Int), 99⟩ (.k2t 0 [⟨(12611278383207 : Int), 999999999999⟩, ⟨(6305639193933 : Int), 499999999999⟩, ⟨(1136966961987 : Int), 99999999999⟩, ⟨(1374115343671 : Int), 99999999999⟩]) (.k2t 0 [⟨(13031148208433 : Int), 999999999999⟩, ⟨(6515574106801 : Int), 499999999999⟩, ⟨(11764271119699 : Int), 999999999999⟩, ⟨(886583092417 : Int), 62499999999⟩])) (.bisect 1 ⟨(213 : Int), 99⟩ (.k2t 0 [⟨(12745423645779 : Int), 999999999999⟩, ⟨(2549084730209 : Int), 199999999999⟩, ⟨(11464474015163 : Int), 999999999999⟩, ⟨(6954449717841 : Int), 499999999999⟩]) (.k2t 0 [⟨(103228177067 : Int), 7812499999⟩, ⟨(6606603335191 : Int), 499999999999⟩, ⟨(11909518926631 : Int), 999999999999⟩, ⟨(14399340950631 : Int), 999999999999⟩]))) (.bisect 0 ⟨(239 : Int), 99⟩ (.bisect 1 ⟨(213 : Int), 99⟩ (.k2t 0 [⟨(13233483068371 : Int), 999999999999⟩, ⟨(13233483074163 : Int), 999999999999⟩, ⟨(3015986686439 : Int), 249999999999⟩, ⟨(1430773697381 : Int), 99999999999⟩]) (.k2t 0 [⟨(6864671483949 : Int), 499999999999⟩, ⟨(6864671487129 : Int), 499999999999⟩, ⟨(12529511921169 : Int), 999999999999⟩, ⟨(2966486459457 : Int), 199999999999⟩])) (.bisect 1 ⟨(213 : Int), 99⟩ (.k2t 0 [⟨(13470249911949 : Int), 999999999999⟩, ⟨(6735124959209 : Int), 499999999999⟩, ⟨(1226064058011 : Int), 99999999999⟩, ⟨(14579847671413 : Int), 999999999999⟩]) (.k2t 0 [⟨(14006924793777 : Int), 999999999999⟩, ⟨(14006924800843 : Int), 999999999999⟩, ⟨(12768956855551 : Int), 999999999999⟩, ⟨(15144029363991 : Int), 999999999999⟩])))
private theorem dirty_y1_std3_c5 : checkLpTreeFlat56 [mkDirtyY1] none [(1, 2)] dirty_y1_std3_b5 dirty_y1_std3_t5 = true := by decide +kernel
noncomputable def dirty_y1_std3_b6 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ }
noncomputable def dirty_y1_std3_t6 : LpTreeL2Plus := .bisect 2 ⟨(113 : Int), 49⟩ (.bisect 0 ⟨(239 : Int), 99⟩ (.bisect 2 ⟨(213 : Int), 99⟩ (.symPrune 1 2) (.k2t 0 [⟨(13729342967897 : Int), 999999999999⟩, ⟨(686467148713 : Int), 49999999999⟩, ⟨(12528962213959 : Int), 999999999999⟩, ⟨(1483289663813 : Int), 99999999999⟩])) (.bisect 2 ⟨(213 : Int), 99⟩ (.symPrune 1 2) (.k2t 0 [⟨(875432799611 : Int), 62499999999⟩, ⟨(3501731200211 : Int), 249999999999⟩, ⟨(12768402935611 : Int), 999999999999⟩, ⟨(15144496394077 : Int), 999999999999⟩]))) (.bisect 0 ⟨(239 : Int), 99⟩ (.bisect 1 ⟨(239 : Int), 99⟩ (.k2t 0 [⟨(1767757637687 : Int), 124999999999⟩, ⟨(28284122217 : Int), 1999999999⟩, ⟨(6454675621299 : Int), 499999999999⟩, ⟨(15275615702537 : Int), 999999999999⟩]) (.k2t 0 [⟨(7231139512649 : Int), 499999999999⟩, ⟨(14462279033037 : Int), 999999999999⟩, ⟨(6596655713269 : Int), 499999999999⟩, ⟨(488392175439 : Int), 31249999999⟩])) (.bisect 1 ⟨(239 : Int), 99⟩ (.k2t 0 [⟨(14462279025297 : Int), 999999999999⟩, ⟨(7231139516519 : Int), 499999999999⟩, ⟨(6596652533163 : Int), 499999999999⟩, ⟨(15628554983211 : Int), 999999999999⟩]) (.k2t 0 [⟨(14827733773281 : Int), 999999999999⟩, ⟨(463366680681 : Int), 31249999999⟩, ⟨(2704892155813 : Int), 199999999999⟩, ⟨(16025365474523 : Int), 999999999999⟩])))
private theorem dirty_y1_std3_c6 : checkLpTreeFlat56 [mkDirtyY1] none [(1, 2)] dirty_y1_std3_b6 dirty_y1_std3_t6 = true := by decide +kernel
noncomputable def dirty_y1_std3_b4 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ }
noncomputable def dirty_y1_std3_t4 : LpTreeL2Plus := .bisect 1 ⟨(113 : Int), 49⟩ dirty_y1_std3_t5 dirty_y1_std3_t6
private theorem dirty_y1_std3_c4 : checkLpTreeFlat56 [mkDirtyY1] none [(1, 2)] dirty_y1_std3_b4 dirty_y1_std3_t4 = true :=
  checkLpTreeFlat56_bisect_eq dirty_y1_std3_b5 dirty_y1_std3_b6 (by decide +kernel) dirty_y1_std3_c5 dirty_y1_std3_c6
noncomputable def box_dirty_y1_std3 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ }
noncomputable def tree_dirty_y1_std3 : LpTreeL2Plus := .bisect 0 ⟨(113 : Int), 49⟩ dirty_y1_std3_t1 dirty_y1_std3_t4
theorem cert_dirty_y1_std3 : checkLpTreeFlat56 [mkDirtyY1] none [(1, 2)] box_dirty_y1_std3 tree_dirty_y1_std3 = true :=
  checkLpTreeFlat56_bisect_eq dirty_y1_std3_b1 dirty_y1_std3_b4 (by decide +kernel) dirty_y1_std3_c1 dirty_y1_std3_c4

/-! ## `clean_y5_lo` (70 evals) -/
noncomputable def clean_y5_lo_b3 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(9657 : Int), 3999⟩ }
noncomputable def clean_y5_lo_t3 : LpTreeL2Plus := .bisect 1 ⟨(113 : Int), 49⟩ (.bisect 4 ⟨(113 : Int), 49⟩ (.monoPin 3 false 0 [] (.k2t 0 [])) (.monoPin 3 false 0 [] (.k2t 0 []))) (.bisect 4 ⟨(113 : Int), 49⟩ (.monoPin 3 false 0 [] (.k2t 0 [])) (.monoPin 3 false 0 [] (.k2t 0 [])))
private theorem clean_y5_lo_c3 : checkLpTreeFlat56 [mkCleanY5] none [] clean_y5_lo_b3 clean_y5_lo_t3 = true := by decide +kernel
noncomputable def clean_y5_lo_b4 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(9657 : Int), 3999⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
noncomputable def clean_y5_lo_t4 : LpTreeL2Plus := .bisect 1 ⟨(113 : Int), 49⟩ (.bisect 4 ⟨(113 : Int), 49⟩ (.monoPin 3 false 0 [] (.k2t 0 [])) (.monoPin 3 false 0 [] (.k2t 0 []))) (.bisect 4 ⟨(113 : Int), 49⟩ (.k2t 0 []) (.quad 0 []))
private theorem clean_y5_lo_c4 : checkLpTreeFlat56 [mkCleanY5] none [] clean_y5_lo_b4 clean_y5_lo_t4 = true := by decide +kernel
noncomputable def clean_y5_lo_b2 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
noncomputable def clean_y5_lo_t2 : LpTreeL2Plus := .bisect 5 ⟨(9657 : Int), 3999⟩ clean_y5_lo_t3 clean_y5_lo_t4
private theorem clean_y5_lo_c2 : checkLpTreeFlat56 [mkCleanY5] none [] clean_y5_lo_b2 clean_y5_lo_t2 = true :=
  checkLpTreeFlat56_bisect_eq clean_y5_lo_b3 clean_y5_lo_b4 (by decide +kernel) clean_y5_lo_c3 clean_y5_lo_c4
noncomputable def clean_y5_lo_b6 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(9657 : Int), 3999⟩ }
noncomputable def clean_y5_lo_t6 : LpTreeL2Plus := .bisect 4 ⟨(113 : Int), 49⟩ (.bisect 0 ⟨(239 : Int), 99⟩ (.monoPin 5 false 0 [] (.quad 0 [])) (.monoPin 5 false 0 [] (.bisect 3 ⟨(557 : Int), 199⟩ (.k2t 0 []) (.k2t 0 [])))) (.bisect 1 ⟨(113 : Int), 49⟩ (.monoPin 3 false 0 [] (.k2t 0 [])) (.monoPin 3 false 0 [] (.k2t 0 [])))
private theorem clean_y5_lo_c6 : checkLpTreeFlat56 [mkCleanY5] none [] clean_y5_lo_b6 clean_y5_lo_t6 = true := by decide +kernel
noncomputable def clean_y5_lo_b7 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(9657 : Int), 3999⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
noncomputable def clean_y5_lo_t7 : LpTreeL2Plus := .bisect 4 ⟨(113 : Int), 49⟩ (.bisect 0 ⟨(239 : Int), 99⟩ (.monoPin 5 false 0 [] (.k2t 0 [])) (.monoPin 5 false 0 [] (.k2t 0 []))) (.bisect 1 ⟨(113 : Int), 49⟩ (.monoPin 3 false 0 [] (.k2t 0 [])) (.quad 0 []))
private theorem clean_y5_lo_c7 : checkLpTreeFlat56 [mkCleanY5] none [] clean_y5_lo_b7 clean_y5_lo_t7 = true := by decide +kernel
noncomputable def clean_y5_lo_b5 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
noncomputable def clean_y5_lo_t5 : LpTreeL2Plus := .bisect 5 ⟨(9657 : Int), 3999⟩ clean_y5_lo_t6 clean_y5_lo_t7
private theorem clean_y5_lo_c5 : checkLpTreeFlat56 [mkCleanY5] none [] clean_y5_lo_b5 clean_y5_lo_t5 = true :=
  checkLpTreeFlat56_bisect_eq clean_y5_lo_b6 clean_y5_lo_b7 (by decide +kernel) clean_y5_lo_c6 clean_y5_lo_c7
noncomputable def clean_y5_lo_b1 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
noncomputable def clean_y5_lo_t1 : LpTreeL2Plus := .bisect 0 ⟨(113 : Int), 49⟩ clean_y5_lo_t2 clean_y5_lo_t5
private theorem clean_y5_lo_c1 : checkLpTreeFlat56 [mkCleanY5] none [] clean_y5_lo_b1 clean_y5_lo_t1 = true :=
  checkLpTreeFlat56_bisect_eq clean_y5_lo_b2 clean_y5_lo_b5 (by decide +kernel) clean_y5_lo_c2 clean_y5_lo_c5
noncomputable def clean_y5_lo_b11 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(113 : Int), 49⟩ ⟨(9657 : Int), 3999⟩ }
noncomputable def clean_y5_lo_t11 : LpTreeL2Plus := .bisect 3 ⟨(557 : Int), 199⟩ (.monoPin 3 false 0 [] (.bisect 2 ⟨(239 : Int), 99⟩ (.k2t 0 []) (.k2t 0 []))) (.monoPin 3 false 0 [] (.quad 0 []))
private theorem clean_y5_lo_c11 : checkLpTreeFlat56 [mkCleanY5] none [] clean_y5_lo_b11 clean_y5_lo_t11 = true := by decide +kernel
noncomputable def clean_y5_lo_b12 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(9657 : Int), 3999⟩ }
noncomputable def clean_y5_lo_t12 : LpTreeL2Plus := .bisect 3 ⟨(557 : Int), 199⟩ (.monoPin 3 false 0 [] (.concaveSplit 4 0 [] (.k2t 0 []) (.monoPin 5 false 0 [] (.k2t 0 [])))) (.monoPin 3 false 0 [] (.concaveSplit 4 0 [] (.k2t 0 []) (.k2t 0 [])))
private theorem clean_y5_lo_c12 : checkLpTreeFlat56 [mkCleanY5] none [] clean_y5_lo_b12 clean_y5_lo_t12 = true := by decide +kernel
noncomputable def clean_y5_lo_b10 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(9657 : Int), 3999⟩ }
noncomputable def clean_y5_lo_t10 : LpTreeL2Plus := .bisect 4 ⟨(113 : Int), 49⟩ clean_y5_lo_t11 clean_y5_lo_t12
private theorem clean_y5_lo_c10 : checkLpTreeFlat56 [mkCleanY5] none [] clean_y5_lo_b10 clean_y5_lo_t10 = true :=
  checkLpTreeFlat56_bisect_eq clean_y5_lo_b11 clean_y5_lo_b12 (by decide +kernel) clean_y5_lo_c11 clean_y5_lo_c12
noncomputable def clean_y5_lo_b13 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(9657 : Int), 3999⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
noncomputable def clean_y5_lo_t13 : LpTreeL2Plus := .bisect 4 ⟨(113 : Int), 49⟩ (.bisect 2 ⟨(239 : Int), 99⟩ (.quad 0 []) (.monoPin 3 false 0 [] (.k2t 0 []))) (.bisect 1 ⟨(113 : Int), 49⟩ (.monoPin 3 false 0 [] (.k2t 0 [])) (.k2t 0 []))
private theorem clean_y5_lo_c13 : checkLpTreeFlat56 [mkCleanY5] none [] clean_y5_lo_b13 clean_y5_lo_t13 = true := by decide +kernel
noncomputable def clean_y5_lo_b9 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
noncomputable def clean_y5_lo_t9 : LpTreeL2Plus := .bisect 5 ⟨(9657 : Int), 3999⟩ clean_y5_lo_t10 clean_y5_lo_t13
private theorem clean_y5_lo_c9 : checkLpTreeFlat56 [mkCleanY5] none [] clean_y5_lo_b9 clean_y5_lo_t9 = true :=
  checkLpTreeFlat56_bisect_eq clean_y5_lo_b10 clean_y5_lo_b13 (by decide +kernel) clean_y5_lo_c10 clean_y5_lo_c13
noncomputable def clean_y5_lo_b16 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(113 : Int), 49⟩ ⟨(9657 : Int), 3999⟩ }
noncomputable def clean_y5_lo_t16 : LpTreeL2Plus := .bisect 3 ⟨(557 : Int), 199⟩ (.bisect 0 ⟨(239 : Int), 99⟩ (.k2t 0 []) (.monoPin 3 false 0 [] (.k2t 0 []))) (.bisect 0 ⟨(239 : Int), 99⟩ (.k2t 0 []) (.k2t 0 []))
private theorem clean_y5_lo_c16 : checkLpTreeFlat56 [mkCleanY5] none [] clean_y5_lo_b16 clean_y5_lo_t16 = true := by decide +kernel
noncomputable def clean_y5_lo_b17 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(9657 : Int), 3999⟩ }
noncomputable def clean_y5_lo_t17 : LpTreeL2Plus := .bisect 3 ⟨(557 : Int), 199⟩ (.monoPin 3 false 0 [] (.concaveSplit 4 0 [] (.k2t 0 []) (.monoPin 5 false 0 [] (.k2t 0 [])))) (.monoPin 3 false 0 [] (.concaveSplit 4 0 [] (.k2t 0 []) (.k2t 0 [])))
private theorem clean_y5_lo_c17 : checkLpTreeFlat56 [mkCleanY5] none [] clean_y5_lo_b17 clean_y5_lo_t17 = true := by decide +kernel
noncomputable def clean_y5_lo_b15 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(9657 : Int), 3999⟩ }
noncomputable def clean_y5_lo_t15 : LpTreeL2Plus := .bisect 4 ⟨(113 : Int), 49⟩ clean_y5_lo_t16 clean_y5_lo_t17
private theorem clean_y5_lo_c15 : checkLpTreeFlat56 [mkCleanY5] none [] clean_y5_lo_b15 clean_y5_lo_t15 = true :=
  checkLpTreeFlat56_bisect_eq clean_y5_lo_b16 clean_y5_lo_b17 (by decide +kernel) clean_y5_lo_c16 clean_y5_lo_c17
noncomputable def clean_y5_lo_b18 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(9657 : Int), 3999⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
noncomputable def clean_y5_lo_t18 : LpTreeL2Plus := .bisect 4 ⟨(113 : Int), 49⟩ (.bisect 0 ⟨(239 : Int), 99⟩ (.quad 0 []) (.monoPin 3 false 0 [] (.k2t 0 []))) (.bisect 1 ⟨(113 : Int), 49⟩ (.monoPin 3 false 0 [] (.k2t 0 [])) (.k2t 0 []))
private theorem clean_y5_lo_c18 : checkLpTreeFlat56 [mkCleanY5] none [] clean_y5_lo_b18 clean_y5_lo_t18 = true := by decide +kernel
noncomputable def clean_y5_lo_b14 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
noncomputable def clean_y5_lo_t14 : LpTreeL2Plus := .bisect 5 ⟨(9657 : Int), 3999⟩ clean_y5_lo_t15 clean_y5_lo_t18
private theorem clean_y5_lo_c14 : checkLpTreeFlat56 [mkCleanY5] none [] clean_y5_lo_b14 clean_y5_lo_t14 = true :=
  checkLpTreeFlat56_bisect_eq clean_y5_lo_b15 clean_y5_lo_b18 (by decide +kernel) clean_y5_lo_c15 clean_y5_lo_c18
noncomputable def clean_y5_lo_b8 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
noncomputable def clean_y5_lo_t8 : LpTreeL2Plus := .bisect 0 ⟨(113 : Int), 49⟩ clean_y5_lo_t9 clean_y5_lo_t14
private theorem clean_y5_lo_c8 : checkLpTreeFlat56 [mkCleanY5] none [] clean_y5_lo_b8 clean_y5_lo_t8 = true :=
  checkLpTreeFlat56_bisect_eq clean_y5_lo_b9 clean_y5_lo_b14 (by decide +kernel) clean_y5_lo_c9 clean_y5_lo_c14
noncomputable def box_clean_y5_lo : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
noncomputable def tree_clean_y5_lo : LpTreeL2Plus := .bisect 2 ⟨(113 : Int), 49⟩ clean_y5_lo_t1 clean_y5_lo_t8
theorem cert_clean_y5_lo : checkLpTreeFlat56 [mkCleanY5] none [] box_clean_y5_lo tree_clean_y5_lo = true :=
  checkLpTreeFlat56_bisect_eq clean_y5_lo_b1 clean_y5_lo_b8 (by decide +kernel) clean_y5_lo_c1 clean_y5_lo_c8

/-! ## `clean_y6_lo` (42 evals) -/
noncomputable def clean_y6_lo_b2 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(5657 : Int), 1999⟩ }
noncomputable def clean_y6_lo_t2 : LpTreeL2Plus := .bisect 5 ⟨(9657 : Int), 3999⟩ (.bisect 3 ⟨(557 : Int), 199⟩ (.bisect 2 ⟨(113 : Int), 49⟩ (.k2t 0 []) (.k2t 0 [])) (.bisect 2 ⟨(113 : Int), 49⟩ (.k2t 0 []) (.k2t 0 []))) (.concaveSplit 5 0 [] (.monoPin 3 false 0 [] (.k2t 0 [])) (.monoPin 3 false 0 [] (.bisect 2 ⟨(113 : Int), 49⟩ (.k2t 0 []) (.k2t 0 []))))
private theorem clean_y6_lo_c2 : checkLpTreeFlat56 [mkCleanY6] none [] clean_y6_lo_b2 clean_y6_lo_t2 = true := by decide +kernel
noncomputable def clean_y6_lo_b4 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(9657 : Int), 3999⟩ }
noncomputable def clean_y6_lo_t4 : LpTreeL2Plus := .bisect 3 ⟨(557 : Int), 199⟩ (.bisect 0 ⟨(239 : Int), 99⟩ (.k2t 0 []) (.concaveSplit 5 0 [] (.k2t 0 []) (.k2t 0 []))) (.bisect 0 ⟨(239 : Int), 99⟩ (.k2t 0 []) (.quad 0 []))
private theorem clean_y6_lo_c4 : checkLpTreeFlat56 [mkCleanY6] none [] clean_y6_lo_b4 clean_y6_lo_t4 = true := by decide +kernel
noncomputable def clean_y6_lo_b5 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(9657 : Int), 3999⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(5657 : Int), 1999⟩ }
noncomputable def clean_y6_lo_t5 : LpTreeL2Plus := .concaveSplit 5 0 [] (.monoPin 3 false 0 [] (.k2t 0 [])) (.monoPin 3 false 0 [] (.bisect 2 ⟨(113 : Int), 49⟩ (.k2t 0 []) (.k2t 0 [])))
private theorem clean_y6_lo_c5 : checkLpTreeFlat56 [mkCleanY6] none [] clean_y6_lo_b5 clean_y6_lo_t5 = true := by decide +kernel
noncomputable def clean_y6_lo_b3 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(5657 : Int), 1999⟩ }
noncomputable def clean_y6_lo_t3 : LpTreeL2Plus := .bisect 5 ⟨(9657 : Int), 3999⟩ clean_y6_lo_t4 clean_y6_lo_t5
private theorem clean_y6_lo_c3 : checkLpTreeFlat56 [mkCleanY6] none [] clean_y6_lo_b3 clean_y6_lo_t3 = true :=
  checkLpTreeFlat56_bisect_eq clean_y6_lo_b4 clean_y6_lo_b5 (by decide +kernel) clean_y6_lo_c4 clean_y6_lo_c5
noncomputable def clean_y6_lo_b1 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(5657 : Int), 1999⟩ }
noncomputable def clean_y6_lo_t1 : LpTreeL2Plus := .bisect 0 ⟨(113 : Int), 49⟩ clean_y6_lo_t2 clean_y6_lo_t3
private theorem clean_y6_lo_c1 : checkLpTreeFlat56 [mkCleanY6] none [] clean_y6_lo_b1 clean_y6_lo_t1 = true :=
  checkLpTreeFlat56_bisect_eq clean_y6_lo_b2 clean_y6_lo_b3 (by decide +kernel) clean_y6_lo_c2 clean_y6_lo_c3
noncomputable def clean_y6_lo_b7 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(113 : Int), 49⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(5657 : Int), 1999⟩ }
noncomputable def clean_y6_lo_t7 : LpTreeL2Plus := .bisect 5 ⟨(9657 : Int), 3999⟩ (.bisect 3 ⟨(557 : Int), 199⟩ (.bisect 1 ⟨(239 : Int), 99⟩ (.k2t 0 []) (.k2t 0 [])) (.bisect 1 ⟨(239 : Int), 99⟩ (.k2t 0 []) (.k2t 0 []))) (.concaveSplit 5 0 [] (.monoPin 3 false 0 [] (.k2t 0 [])) (.monoPin 3 false 0 [] (.bisect 2 ⟨(113 : Int), 49⟩ (.k2t 0 []) (.k2t 0 []))))
private theorem clean_y6_lo_c7 : checkLpTreeFlat56 [mkCleanY6] none [] clean_y6_lo_b7 clean_y6_lo_t7 = true := by decide +kernel
noncomputable def clean_y6_lo_b8 : CBox6 := { lo := vec6 ⟨(113 : Int), 49⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(5657 : Int), 1999⟩ }
noncomputable def clean_y6_lo_t8 : LpTreeL2Plus := .bisect 5 ⟨(9657 : Int), 3999⟩ (.bisect 3 ⟨(557 : Int), 199⟩ (.bisect 0 ⟨(239 : Int), 99⟩ (.k2t 0 []) (.quad 0 [])) (.bisect 0 ⟨(239 : Int), 99⟩ (.k2t 0 []) (.k2t 0 []))) (.concaveSplit 5 0 [] (.monoPin 3 false 0 [] (.k2t 0 [])) (.monoPin 3 false 0 [] (.bisect 0 ⟨(239 : Int), 99⟩ (.k2t 0 []) (.k2t 0 []))))
private theorem clean_y6_lo_c8 : checkLpTreeFlat56 [mkCleanY6] none [] clean_y6_lo_b8 clean_y6_lo_t8 = true := by decide +kernel
noncomputable def clean_y6_lo_b6 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(113 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(5657 : Int), 1999⟩ }
noncomputable def clean_y6_lo_t6 : LpTreeL2Plus := .bisect 0 ⟨(113 : Int), 49⟩ clean_y6_lo_t7 clean_y6_lo_t8
private theorem clean_y6_lo_c6 : checkLpTreeFlat56 [mkCleanY6] none [] clean_y6_lo_b6 clean_y6_lo_t6 = true :=
  checkLpTreeFlat56_bisect_eq clean_y6_lo_b7 clean_y6_lo_b8 (by decide +kernel) clean_y6_lo_c7 clean_y6_lo_c8
noncomputable def box_clean_y6_lo : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(5657 : Int), 1999⟩ }
noncomputable def tree_clean_y6_lo : LpTreeL2Plus := .bisect 1 ⟨(113 : Int), 49⟩ clean_y6_lo_t1 clean_y6_lo_t6
theorem cert_clean_y6_lo : checkLpTreeFlat56 [mkCleanY6] none [] box_clean_y6_lo tree_clean_y6_lo = true :=
  checkLpTreeFlat56_bisect_eq clean_y6_lo_b1 clean_y6_lo_b6 (by decide +kernel) clean_y6_lo_c1 clean_y6_lo_c6

/-! ## `num1_lag_300` (4 evals) -/
noncomputable def box_num1_lag_300 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(3 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(3 : Int), 0⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ }
noncomputable def tree_num1_lag_300 : LpTreeL2Plus := .bisect 2 ⟨(113 : Int), 49⟩ (.bisect 1 ⟨(113 : Int), 49⟩ (.k2t 0 []) (.k2t 0 [])) (.bisect 1 ⟨(113 : Int), 49⟩ (.k2t 0 []) (.k2t 0 []))
theorem cert_num1_lag_300 : checkLpTreeFlat56 [mkLagNum1] none [] box_num1_lag_300 tree_num1_lag_300 = true := by decide +kernel

/-! ## `num1_lag_305` (4 evals) -/
noncomputable def box_num1_lag_305 : CBox6 := { lo := vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(61 : Int), 19⟩ ⟨(2 : Int), 0⟩ ⟨(63 : Int), 24⟩, hi := vec6 ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(63 : Int), 24⟩ ⟨(61 : Int), 19⟩ ⟨(63 : Int), 24⟩ ⟨(5657 : Int), 1999⟩ }
noncomputable def tree_num1_lag_305 : LpTreeL2Plus := .bisect 2 ⟨(113 : Int), 49⟩ (.bisect 1 ⟨(113 : Int), 49⟩ (.k2t 0 []) (.k2t 0 [])) (.bisect 1 ⟨(113 : Int), 49⟩ (.k2t 0 []) (.k2t 0 []))
theorem cert_num1_lag_305 : checkLpTreeFlat56 [mkLagNum1] none [] box_num1_lag_305 tree_num1_lag_305 = true := by decide +kernel

end Kepler.Text.Local.QuadDirect
