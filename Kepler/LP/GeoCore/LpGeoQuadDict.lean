/-
  Kepler.Text.LP.GeoCore.LpGeoQuadDict — quad block (ineq118/119/120) geometric
  dictionary: W0 = `y7_fan` and the four missing y-bounds (HOL
  `lp_ineqs_proofs.vhl:1306-1323`); W1+ = the 4-dart dictionary (see PLAN.md).

  Lane `hlp-geocore-quad-w1` (user/orchestrator 2026-12-10 GO: Part A only;
  the `LpVarX.y7` model column is DEFERRED, see
  `docs/def-fix-charters/hlp-geocore-y7/charter.md` §4).

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.LP.GeoCore.LpGeoIneq106

@[expose] public section

set_option maxHeartbeats 1000000

namespace Kepler.Text.LP.GeoCore.Quad

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-! ## §1 `y7Fan` (HOL `y7_fan`, lp_ineqs_defs.hl:35) -/

/-- HOL `y7_fan` (`lp_ineqs_defs.hl:35`):
`norm (FST ((inverse (f_fan_pair_ext (V,E)) POWER 2) x))`.
Lean rendering: `inverse ↦ Function.invFun`, `POWER 2 ↦` two `invFun`s,
`norm (FST ·) ↦ ‖·.1‖` (same rendering as `y3Fan`). -/
noncomputable def y7Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  ‖(Function.invFun (fFanPairExt 0 V E)
      (Function.invFun (fFanPairExt 0 V E) d)).1‖

/-- HOL semantics identity (definitional, `rfl`): `y7_fan d = y3_fan (inverse f d)`. -/
theorem y7Fan_eq_y3Fan_inv (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    y7Fan V E d = y3Fan V E (Function.invFun (fFanPairExt 0 V E) d) := rfl

/-! ## §2 The four missing upper/lower bounds (HOL lp_ineqs_proofs:1306-1323) -/

/-- HOL `y7_lo` (`lp_ineqs_proofs:1306`): `2 ≤ y7_fan (V,E) d`
(`y7 = y3 ∘ inv f`, `ifd_in` twice + `norm_v`). -/
theorem y7_lo (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y7Fan V E d := by
  have h1 : Function.invFun (fFanPairExt 0 V E) d ∈ dart1OfFan V E := yk_ifd_in hfan hd
  have h2 : Function.invFun (fFanPairExt 0 V E)
      (Function.invFun (fFanPairExt 0 V E) d) ∈ dart1OfFan V E := yk_ifd_in hfan h1
  show (2 : ℝ) ≤ ‖(Function.invFun (fFanPairExt 0 V E)
    (Function.invFun (fFanPairExt 0 V E) d)).1‖
  exact (yk_norm_v hsub (yk_in_dart_inV hfan h2).1).1

/-- HOL `y7_hi` (`lp_ineqs_proofs:1312`): `y7_fan (V,E) d ≤ 2 * h0`. -/
theorem y7_hi (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y7Fan V E d ≤ 2 * h0 := by
  have h1 : Function.invFun (fFanPairExt 0 V E) d ∈ dart1OfFan V E := yk_ifd_in hfan hd
  have h2 : Function.invFun (fFanPairExt 0 V E)
      (Function.invFun (fFanPairExt 0 V E) d) ∈ dart1OfFan V E := yk_ifd_in hfan h1
  show ‖(Function.invFun (fFanPairExt 0 V E)
    (Function.invFun (fFanPairExt 0 V E) d)).1‖ ≤ 2 * h0
  exact (yk_norm_v hsub (yk_in_dart_inV hfan h2).1).2

/-- HOL `y8_lo` (`lp_ineqs_proofs:1318`): `2 ≤ y8_fan (V,E) d`
(`y8 = y5 ∘ inv f`, `pack_dist`). -/
theorem y8_lo (hfan : FAN 0 V E) (hpack : Packing V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y8Fan V E d := by
  have h2 : Function.invFun (fFanPairExt 0 V E)
      (Function.invFun (fFanPairExt 0 V E) d) ∈ dart1OfFan V E :=
    yk_ifd_in hfan (yk_ifd_in hfan hd)
  unfold y8Fan y5Fan
  exact yk_pack_dist hfan hpack h2

/-- HOL `y9_lo` (`lp_ineqs_proofs:1321`): `2 ≤ y9_fan (V,E) d`
(`y9 = dist (f d)`, `pack_dist`). -/
theorem y9_lo (hfan : FAN 0 V E) (hpack : Packing V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y9Fan V E d := by
  unfold y9Fan
  exact yk_pack_dist hfan hpack (yk_fd_in hfan hd)

/-! ## §3 Four-dart face cycle (HOL `face4_eq`, lp_ineqs_proofs.vhl:658-701) -/

/-- **Four-dart face cycle** (HOL `face4_eq`): on a 4-dart face through `(v,w)`,
with `u = σ_w⁻¹ v` and `w' = σ_u⁻¹ w`, the face is the cycle
`(v,w) → (w,u) → (u,w') → (w',v) → (v,w)`; in particular `w' = σ_v w`,
`u = σ_{w'} v`, and the four `fFanPairExt` steps hold. -/
theorem fan4_cycle {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h4 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 4) :
    let u := inverse1SigmaFan 0 V E w v
    let w' := inverse1SigmaFan 0 V E u w
    (hypermapOfFanTl V E hfan).face (v, w) = {(v, w), (w, u), (u, w'), (w', v)} ∧
    (w, u) ∈ dart1OfFan V E ∧ (u, w') ∈ dart1OfFan V E ∧ (w', v) ∈ dart1OfFan V E ∧
    sigmaFan 0 V E v w = w' ∧ sigmaFan 0 V E w' v = u ∧
    fFanPairExt 0 V E (v, w) = (w, u) ∧
    fFanPairExt 0 V E (w, u) = (u, w') ∧
    fFanPairExt 0 V E (u, w') = (w', v) ∧
    fFanPairExt 0 V E (w', v) = (v, w) := by
  set H := hypermapOfFanTl V E hfan
  set u : V3 := inverse1SigmaFan 0 V E w v with hu_def
  set w' : V3 := inverse1SigmaFan 0 V E u w with hw'_def
  set v3 : V3 := inverse1SigmaFan 0 V E w' u with hv3_def
  -- edge facts
  have hvwE : {v, w} ∈ E := hd
  have hwvE : {w, v} ∈ E := by rw [Set.pair_comm]; exact hvwE
  have hwuE : {w, u} ∈ E := by
    have h := (INVERSE1_SIGMA_FAN hfan).1 v hwvE
    rwa [← hu_def] at h
  have huwE : {u, w} ∈ E := by rw [Set.pair_comm]; exact hwuE
  have huw'E : {u, w'} ∈ E := by
    have h := (INVERSE1_SIGMA_FAN hfan).1 w huwE
    rwa [← hw'_def] at h
  have hw'uE : {w', u} ∈ E := by rw [Set.pair_comm]; exact huw'E
  have hw'v3E : {w', v3} ∈ E := by
    have h := (INVERSE1_SIGMA_FAN hfan).1 u hw'uE
    rwa [← hv3_def] at h
  -- dart memberships
  have hwu1 : (w, u) ∈ dart1OfFan V E := by show {w, u} ∈ E; exact hwuE
  have huw'1 : (u, w') ∈ dart1OfFan V E := by show {u, w'} ∈ E; exact huw'E
  have hw'v3_1 : (w', v3) ∈ dart1OfFan V E := by show {w', v3} ∈ E; exact hw'v3E
  -- one-step face-map equations
  have hx0 : H.faceMap (v, w) = (w, u) := by
    rw [faceMapTl_apply hd]
    show (w, inverseSigmaFan 0 V E w v) = (w, u)
    rw [hu_def, inverse_sigma_fan_eq_inverse1 hfan hwvE]
  have hx1 : H.faceMap (w, u) = (u, w') := by
    rw [faceMapTl_apply hwu1]
    show (u, inverseSigmaFan 0 V E u w) = (u, w')
    rw [hw'_def, inverse_sigma_fan_eq_inverse1 hfan huwE]
  have hx2 : H.faceMap (u, w') = (w', v3) := by
    rw [faceMapTl_apply huw'1]
    show (w', inverseSigmaFan 0 V E w' u) = (w', v3)
    rw [hv3_def, inverse_sigma_fan_eq_inverse1 hfan hw'uE]
  -- iterates
  have hf2 : (H.faceMap^[2]) (v, w) = (u, w') := by
    simp [Function.iterate_succ_apply', hx0, hx1]
  have hf3 : (H.faceMap^[3]) (v, w) = (w', v3) := by
    simp [Function.iterate_succ_apply', hx0, hx1, hx2]
  -- distinctness of x0 = (v,w), x1 = (w,u), x2 = (u,w'), x3 = (w',v3)
  have hne01 : (v, w) ≠ (w, u) := fun h => edge_ne_of_fan hfan hvwE (congrArg Prod.fst h)
  have hne12 : (w, u) ≠ (u, w') := fun h => edge_ne_of_fan hfan hwuE (congrArg Prod.fst h)
  have hne23 : (u, w') ≠ (w', v3) := fun h => edge_ne_of_fan hfan huw'E (congrArg Prod.fst h)
  have hne02 : (v, w) ≠ (u, w') := by
    intro h
    have hfix : (H.faceMap^[2]) (v, w) = (v, w) := by rw [hf2]; exact h.symm
    have hle : (H.face (v, w)).ncard ≤ 2 := card_orbit_le H.faceMap (by omega) hfix
    omega
  have hne03 : (v, w) ≠ (w', v3) := by
    intro h
    have hfix : (H.faceMap^[3]) (v, w) = (v, w) := by rw [hf3]; exact h.symm
    have hle : (H.face (v, w)).ncard ≤ 3 := card_orbit_le H.faceMap (by omega) hfix
    omega
  have hne13 : (w, u) ≠ (w', v3) := by
    intro h
    apply hne02
    have h' : H.faceMap (v, w) = H.faceMap (u, w') := by rw [hx0, hx2]; exact h
    exact H.faceMap.injective h'
  -- the four points exhaust the face
  have hsub : ({(v, w), (w, u), (u, w'), (w', v3)} : Set (V3 × V3)) ⊆ H.face (v, w) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simpa using hx0⟩
    · exact ⟨2, by simpa [Equiv.Perm.coe_pow] using hf2⟩
    · exact ⟨3, by simpa [Equiv.Perm.coe_pow] using hf3⟩
  have hcard4 : ({(v, w), (w, u), (u, w'), (w', v3)} : Set (V3 × V3)).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp [hne01, hne02, hne03]),
        Set.ncard_insert_of_notMem (by simp [hne12, hne13]),
        Set.ncard_insert_of_notMem (by simp [hne23]), Set.ncard_singleton]
  have hface4 : H.face (v, w) = {(v, w), (w, u), (u, w'), (w', v3)} :=
    (Set.eq_of_subset_of_ncard_le hsub (by omega) (H.face_finite _)).symm
  -- the fourth iterate lands back on x0
  set v4 : V3 := inverse1SigmaFan 0 V E v3 w' with hv4_def
  have hx3 : H.faceMap (w', v3) = (v3, v4) := by
    rw [faceMapTl_apply hw'v3_1]
    show (v3, inverseSigmaFan 0 V E v3 w') = (v3, v4)
    rw [hv4_def, inverse_sigma_fan_eq_inverse1 hfan (by rw [Set.pair_comm]; exact hw'v3E)]
  have hx4eq : (v3, v4) = (v, w) := by
    have hx4iter : (H.faceMap^[4]) (v, w) = (v3, v4) := by
      simp [Function.iterate_succ_apply', hx0, hx1, hx2, hx3]
    have hx4pow : (H.faceMap ^ 4) (v, w) = (v3, v4) := by
      simpa [Equiv.Perm.coe_pow] using hx4iter
    have hmem : (v3, v4) ∈ H.face (v, w) := by
      have h0 : (H.faceMap ^ 4) (v, w) ∈ H.face (v, w) := ⟨4, rfl⟩
      rwa [hx4pow] at h0
    rw [hface4] at hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h | h
    · exact h
    · exfalso
      have h' : H.faceMap (w', v3) = H.faceMap (v, w) := by rw [hx3, hx0]; exact h
      exact hne03 (H.faceMap.injective h').symm
    · exfalso
      have h' : H.faceMap (w', v3) = H.faceMap (w, u) := by rw [hx3, hx1]; exact h
      exact hne13 (H.faceMap.injective h').symm
    · exfalso
      have h' : H.faceMap (w', v3) = H.faceMap (u, w') := by rw [hx3, hx2]; exact h
      exact hne23 (H.faceMap.injective h').symm
  have hv3 : v3 = v := congrArg Prod.fst hx4eq
  have hv4 : v4 = w := congrArg Prod.snd hx4eq
  have hinv1vw' : inverse1SigmaFan 0 V E v w' = w := by
    rw [← hv3]
    exact hv4
  have hvw'E : {v, w'} ∈ E := by
    have h : {w', v3} ∈ E := hw'v3E
    rw [hv3] at h
    rwa [Set.pair_comm] at h
  have hσvw : sigmaFan 0 V E v w = w' := by
    have h := (INVERSE1_SIGMA_FAN hfan).2.1 w' hvw'E
    rwa [hinv1vw'] at h
  have hσw'v : sigmaFan 0 V E w' v = u := by
    have h := (INVERSE1_SIGMA_FAN hfan).2.1 u hw'uE
    rw [← hv3_def] at h
    rwa [hv3] at h
  have hw'v1 : (w', v) ∈ dart1OfFan V E := by
    show {w', v} ∈ E
    rw [Set.pair_comm]
    exact hvw'E
  have hx2' : fFanPairExt 0 V E (u, w') = (w', v) := by
    rw [fFanPairExt, if_pos huw'1]
    show (w', inverseSigmaFan 0 V E w' u) = (w', v)
    rw [← inverse_sigma_fan_eq_inverse1 hfan hw'uE, ← hv3_def, hv3]
  have hx3' : fFanPairExt 0 V E (w', v) = (v, w) := by
    rw [fFanPairExt, if_pos hw'v1]
    show (v, inverseSigmaFan 0 V E v w') = (v, w)
    rw [← inverse_sigma_fan_eq_inverse1 hfan hvw'E, hinv1vw']
  have hx0' : fFanPairExt 0 V E (v, w) = (w, u) := by
    rw [fFanPairExt, if_pos hd]
    show (w, inverseSigmaFan 0 V E w v) = (w, u)
    rw [hu_def, inverse_sigma_fan_eq_inverse1 hfan hwvE]
  have hx1' : fFanPairExt 0 V E (w, u) = (u, w') := by
    rw [fFanPairExt, if_pos hwu1]
    show (u, inverseSigmaFan 0 V E u w) = (u, w')
    rw [hw'_def, inverse_sigma_fan_eq_inverse1 hfan huwE]
  rw [hv3] at hface4
  exact ⟨hface4, hwu1, huw'1, hw'v1, hσvw, hσw'v, hx0', hx1', hx2', hx3'⟩

/-! ## §4 Inverse-power and y-dictionary (HOL lp_ineqs_proofs:1612-1645) -/

/-- HOL `inverse_f_fan_pair_ext_power2` (`lp_ineqs_proofs:1612`):
`(inv f)² (v,w) = (u, w')` on a 4-dart face. -/
theorem inverse_fFanPairExt_power2 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h4 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 4) :
    let u := inverse1SigmaFan 0 V E w v
    let w' := inverse1SigmaFan 0 V E u w
    Function.invFun (fFanPairExt 0 V E)
        (Function.invFun (fFanPairExt 0 V E) (v, w)) = (u, w') := by
  dsimp only
  obtain ⟨-, hwu1, huw'1, hw'v1, hσvw, hσw'v, -, -, -, -⟩ := fan4_cycle hfan hd h4
  rw [yk_invFunFFanPairExt_apply hfan (v, w), if_pos hd, hσvw]
  rw [yk_invFunFFanPairExt_apply hfan, if_pos hw'v1, hσw'v]

/-- HOL `y78_eq` (`lp_ineqs_proofs:1622`): `y8 = dist (w',u)` and `y7 = ‖u‖`. -/
theorem y78_eq {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h4 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 4) :
    let u := inverse1SigmaFan 0 V E w v
    let w' := inverse1SigmaFan 0 V E u w
    y8Fan V E (v, w) = dist w' u ∧ y7Fan V E (v, w) = ‖u‖ := by
  dsimp only
  have hinv2 := inverse_fFanPairExt_power2 hfan hd h4
  dsimp only at hinv2
  constructor
  · show dist (Function.invFun (fFanPairExt 0 V E)
        (Function.invFun (fFanPairExt 0 V E) (v, w))).1
      (Function.invFun (fFanPairExt 0 V E)
        (Function.invFun (fFanPairExt 0 V E) (v, w))).2 = dist
      (inverse1SigmaFan 0 V E (inverse1SigmaFan 0 V E w v) w)
      (inverse1SigmaFan 0 V E w v)
    rw [hinv2]
    exact dist_comm _ _
  · show ‖(Function.invFun (fFanPairExt 0 V E)
        (Function.invFun (fFanPairExt 0 V E) (v, w))).1‖
      = ‖inverse1SigmaFan 0 V E w v‖
    rw [hinv2]

/-- HOL `y9_eq` (`lp_ineqs_proofs:1634`): `y9 = dist (w,u)` on a 4-dart. -/
theorem y9_eq {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h4 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 4) :
    let u := inverse1SigmaFan 0 V E w v
    let w' := inverse1SigmaFan 0 V E u w
    y9Fan V E (v, w) = dist w u := by
  dsimp only
  obtain ⟨-, -, -, -, -, -, hx0, -, -, -⟩ := fan4_cycle hfan hd h4
  show dist (fFanPairExt 0 V E (v, w)).1 (fFanPairExt 0 V E (v, w)).2
    = dist w (inverse1SigmaFan 0 V E w v)
  rw [hx0]

/-! ## §5 The `dart4_yf_eq` / `dart4_y_invf_eq` / `dart4_cross_eq_y4'` dictionary
(HOL lp_ineqs_proofs:1793-1868) -/

/-- HOL `dart4_f_fan_pair_ext_power2` (`lp_ineqs_proofs:1793`):
`f² = (inv f)²` on a 4-dart. -/
theorem dart4_fFanPairExt_power2 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h4 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 4) :
    let u := inverse1SigmaFan 0 V E w v
    let w' := inverse1SigmaFan 0 V E u w
    fFanPairExt 0 V E (fFanPairExt 0 V E (v, w))
      = Function.invFun (fFanPairExt 0 V E)
          (Function.invFun (fFanPairExt 0 V E) (v, w)) := by
  set u : V3 := inverse1SigmaFan 0 V E w v with hu_def
  set w' : V3 := inverse1SigmaFan 0 V E u w with hw'_def
  have h4c := fan4_cycle hfan hd h4
  dsimp only at h4c
  rw [← hu_def, ← hw'_def] at h4c
  obtain ⟨-, -, -, -, -, -, hx0, hx1, -, -⟩ := h4c
  have hinv2 := inverse_fFanPairExt_power2 hfan hd h4
  dsimp only at hinv2
  rw [← hu_def, ← hw'_def] at hinv2
  rw [hx0, hx1, hinv2]

/-- HOL `dart4_yf_eq` (`lp_ineqs_proofs:1818`): the eight `y`-dictionary
equations from `d = (v,w)` to `f d`. -/
theorem dart4_yf_eq {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h4 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 4) :
    let u := inverse1SigmaFan 0 V E w v
    let w' := inverse1SigmaFan 0 V E u w
    y1Fan (fFanPairExt 0 V E (v, w)) = y2Fan (v, w) ∧
    y2Fan (fFanPairExt 0 V E (v, w)) = y7Fan V E (v, w) ∧
    y3Fan V E (fFanPairExt 0 V E (v, w)) = y1Fan (v, w) ∧
    y5Fan V E (fFanPairExt 0 V E (v, w)) = y6Fan (v, w) ∧
    y6Fan (fFanPairExt 0 V E (v, w)) = y9Fan V E (v, w) ∧
    y7Fan V E (fFanPairExt 0 V E (v, w)) = y3Fan V E (v, w) ∧
    y8Fan V E (fFanPairExt 0 V E (v, w)) = y5Fan V E (v, w) ∧
    y9Fan V E (fFanPairExt 0 V E (v, w)) = y8Fan V E (v, w) := by
  set u : V3 := inverse1SigmaFan 0 V E w v with hu_def
  set w' : V3 := inverse1SigmaFan 0 V E u w with hw'_def
  have h4c := fan4_cycle hfan hd h4
  dsimp only at h4c
  rw [← hu_def, ← hw'_def] at h4c
  obtain ⟨-, hwu1, huw'1, hw'v1, hσvw, hσw'v, hx0, hx1, hx2, hx3⟩ := h4c
  have huw'E : {u, w'} ∈ E := huw'1
  have huwE : {u, w} ∈ E := by rw [Set.pair_comm]; exact hwu1
  have hinv2 := inverse_fFanPairExt_power2 hfan hd h4
  dsimp only at hinv2
  rw [← hu_def, ← hw'_def] at hinv2
  -- inverse-map computations
  have hinvwu : Function.invFun (fFanPairExt 0 V E) (w, u) = (v, w) := by
    rw [yk_invFunFFanPairExt_apply hfan (w, u), if_pos hwu1]
    have h : sigmaFan 0 V E w u = v := by
      have h := (INVERSE1_SIGMA_FAN hfan).2.1 v (by rw [Set.pair_comm]; exact hd)
      rwa [← hu_def] at h
    rw [h]
  have hinvvw : Function.invFun (fFanPairExt 0 V E) (v, w) = (w', v) := by
    rw [yk_invFunFFanPairExt_apply hfan (v, w), if_pos hd, hσvw]
  have hinvuw' : Function.invFun (fFanPairExt 0 V E) (u, w') = (w, u) := by
    rw [yk_invFunFFanPairExt_apply hfan (u, w'), if_pos huw'1]
    have h : sigmaFan 0 V E u w' = w := by
      have h := (INVERSE1_SIGMA_FAN hfan).2.1 w huwE
      rwa [← hw'_def] at h
    rw [h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- y1 (f d) = y2 d
    show ‖(fFanPairExt 0 V E (v, w)).1‖ = ‖(v, w).2‖
    rw [hx0]
  · -- y2 (f d) = y7 d
    show ‖(fFanPairExt 0 V E (v, w)).2‖
      = ‖(Function.invFun (fFanPairExt 0 V E)
          (Function.invFun (fFanPairExt 0 V E) (v, w))).1‖
    rw [hx0, hinv2]
  · -- y3 (f d) = y1 d
    show ‖(Function.invFun (fFanPairExt 0 V E) (fFanPairExt 0 V E (v, w))).1‖
      = ‖(v, w).1‖
    rw [hx0, hinvwu]
  · -- y5 (f d) = y6 d
    show dist (Function.invFun (fFanPairExt 0 V E) (fFanPairExt 0 V E (v, w))).1
        (Function.invFun (fFanPairExt 0 V E) (fFanPairExt 0 V E (v, w))).2
      = dist (v, w).1 (v, w).2
    rw [hx0, hinvwu]
  · -- y6 (f d) = y9 d
    show dist (fFanPairExt 0 V E (v, w)).1 (fFanPairExt 0 V E (v, w)).2
      = dist (fFanPairExt 0 V E (v, w)).1 (fFanPairExt 0 V E (v, w)).2
    rfl
  · -- y7 (f d) = y3 d
    show ‖(Function.invFun (fFanPairExt 0 V E)
        (Function.invFun (fFanPairExt 0 V E)
          (fFanPairExt 0 V E (v, w)))).1‖
      = ‖(Function.invFun (fFanPairExt 0 V E) (v, w)).1‖
    rw [hx0, hinvwu, hinvvw]
  · -- y8 (f d) = y5 d
    show y5Fan V E (Function.invFun (fFanPairExt 0 V E) (fFanPairExt 0 V E (v, w)))
      = y5Fan V E (v, w)
    rw [hx0, hinvwu]
  · -- y9 (f d) = y8 d
    show dist (fFanPairExt 0 V E (fFanPairExt 0 V E (v, w))).1
        (fFanPairExt 0 V E (fFanPairExt 0 V E (v, w))).2
      = y8Fan V E (v, w)
    rw [hx0, hx1]
    unfold y8Fan y5Fan
    rw [hinv2]

/-- HOL `dart4_y_invf_eq` (`lp_ineqs_proofs:1835`): the eight `y`-dictionary
equations from `d = (v,w)` to `inv f d`. -/
theorem dart4_y_invf_eq {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h4 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 4) :
    let u := inverse1SigmaFan 0 V E w v
    let w' := inverse1SigmaFan 0 V E u w
    y1Fan (Function.invFun (fFanPairExt 0 V E) (v, w)) = y3Fan V E (v, w) ∧
    y2Fan (Function.invFun (fFanPairExt 0 V E) (v, w)) = y1Fan (v, w) ∧
    y3Fan V E (Function.invFun (fFanPairExt 0 V E) (v, w)) = y7Fan V E (v, w) ∧
    y5Fan V E (Function.invFun (fFanPairExt 0 V E) (v, w)) = y8Fan V E (v, w) ∧
    y6Fan (Function.invFun (fFanPairExt 0 V E) (v, w)) = y5Fan V E (v, w) ∧
    y7Fan V E (Function.invFun (fFanPairExt 0 V E) (v, w)) = y2Fan (v, w) ∧
    y8Fan V E (Function.invFun (fFanPairExt 0 V E) (v, w)) = y9Fan V E (v, w) ∧
    y9Fan V E (Function.invFun (fFanPairExt 0 V E) (v, w)) = y6Fan (v, w) := by
  set u : V3 := inverse1SigmaFan 0 V E w v with hu_def
  set w' : V3 := inverse1SigmaFan 0 V E u w with hw'_def
  have h4c := fan4_cycle hfan hd h4
  dsimp only at h4c
  rw [← hu_def, ← hw'_def] at h4c
  obtain ⟨-, hwu1, huw'1, hw'v1, hσvw, hσw'v, hx0, hx1, hx2, hx3⟩ := h4c
  have huw'E : {u, w'} ∈ E := huw'1
  have huwE : {u, w} ∈ E := by rw [Set.pair_comm]; exact hwu1
  have hinv2 := inverse_fFanPairExt_power2 hfan hd h4
  dsimp only at hinv2
  rw [← hu_def, ← hw'_def] at hinv2
  have hinvvw : Function.invFun (fFanPairExt 0 V E) (v, w) = (w', v) := by
    rw [yk_invFunFFanPairExt_apply hfan (v, w), if_pos hd, hσvw]
  have hinvw'v : Function.invFun (fFanPairExt 0 V E) (w', v) = (u, w') := by
    rw [yk_invFunFFanPairExt_apply hfan (w', v), if_pos hw'v1, hσw'v]
  have hinvuw' : Function.invFun (fFanPairExt 0 V E) (u, w') = (w, u) := by
    rw [yk_invFunFFanPairExt_apply hfan (u, w'), if_pos huw'1]
    have h : sigmaFan 0 V E u w' = w := by
      have h := (INVERSE1_SIGMA_FAN hfan).2.1 w huwE
      rwa [← hw'_def] at h
    rw [h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- y1 (inv d) = y3 d
    show ‖(Function.invFun (fFanPairExt 0 V E) (v, w)).1‖
      = ‖(Function.invFun (fFanPairExt 0 V E) (v, w)).1‖
    rfl
  · -- y2 (inv d) = y1 d
    show ‖(Function.invFun (fFanPairExt 0 V E) (v, w)).2‖ = ‖(v, w).1‖
    rw [hinvvw]
  · -- y3 (inv d) = y7 d
    show ‖(Function.invFun (fFanPairExt 0 V E)
        (Function.invFun (fFanPairExt 0 V E) (v, w))).1‖
      = ‖(Function.invFun (fFanPairExt 0 V E)
          (Function.invFun (fFanPairExt 0 V E) (v, w))).1‖
    rfl
  · -- y5 (inv d) = y8 d
    show dist (Function.invFun (fFanPairExt 0 V E)
          (Function.invFun (fFanPairExt 0 V E) (v, w))).1
        (Function.invFun (fFanPairExt 0 V E)
          (Function.invFun (fFanPairExt 0 V E) (v, w))).2
      = dist (Function.invFun (fFanPairExt 0 V E)
          (Function.invFun (fFanPairExt 0 V E) (v, w))).1
        (Function.invFun (fFanPairExt 0 V E)
          (Function.invFun (fFanPairExt 0 V E) (v, w))).2
    rfl
  · -- y6 (inv d) = y5 d
    show dist (Function.invFun (fFanPairExt 0 V E) (v, w)).1
        (Function.invFun (fFanPairExt 0 V E) (v, w)).2
      = dist (Function.invFun (fFanPairExt 0 V E) (v, w)).1
          (Function.invFun (fFanPairExt 0 V E) (v, w)).2
    rfl
  · -- y7 (inv d) = y2 d
    show ‖(Function.invFun (fFanPairExt 0 V E)
        (Function.invFun (fFanPairExt 0 V E)
          (Function.invFun (fFanPairExt 0 V E) (v, w)))).1‖ = ‖(v, w).2‖
    rw [hinvvw, hinvw'v, hinvuw']
  · -- y8 (inv d) = y9 d
    show y5Fan V E (Function.invFun (fFanPairExt 0 V E)
        (Function.invFun (fFanPairExt 0 V E) (v, w)))
      = dist (fFanPairExt 0 V E (v, w)).1 (fFanPairExt 0 V E (v, w)).2
    rw [hinvvw, hinvw'v]
    unfold y5Fan
    rw [hinvuw', hx0]
  · -- y9 (inv d) = y6 d
    show dist (fFanPairExt 0 V E
        (Function.invFun (fFanPairExt 0 V E) (v, w))).1
        (fFanPairExt 0 V E (Function.invFun (fFanPairExt 0 V E) (v, w))).2
      = dist (v, w).1 (v, w).2
    rw [hinvvw, hx3]

/-- HOL `dart4_cross_eq_y4'` (`lp_ineqs_proofs:1857`):
`y4'_fan (f d) = y4'_fan (inv f d)` on a 4-dart. -/
theorem dart4_cross_eq_y4' {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h4 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 4) :
    let u := inverse1SigmaFan 0 V E w v
    let w' := inverse1SigmaFan 0 V E u w
    y4pFan V E (fFanPairExt 0 V E (v, w))
      = y4pFan V E (Function.invFun (fFanPairExt 0 V E) (v, w)) := by
  set u : V3 := inverse1SigmaFan 0 V E w v with hu_def
  set w' : V3 := inverse1SigmaFan 0 V E u w with hw'_def
  have h4c := fan4_cycle hfan hd h4
  dsimp only at h4c
  rw [← hu_def, ← hw'_def] at h4c
  obtain ⟨-, hwu1, huw'1, hw'v1, hσvw, hσw'v, hx0, hx1, hx2, hx3⟩ := h4c
  have huw'E : {u, w'} ∈ E := huw'1
  have huwE : {u, w} ∈ E := by rw [Set.pair_comm]; exact hwu1
  have hinvwu : Function.invFun (fFanPairExt 0 V E) (w, u) = (v, w) := by
    rw [yk_invFunFFanPairExt_apply hfan (w, u), if_pos hwu1]
    have h : sigmaFan 0 V E w u = v := by
      have h := (INVERSE1_SIGMA_FAN hfan).2.1 v (by rw [Set.pair_comm]; exact hd)
      rwa [← hu_def] at h
    rw [h]
  have hinvvw : Function.invFun (fFanPairExt 0 V E) (v, w) = (w', v) := by
    rw [yk_invFunFFanPairExt_apply hfan (v, w), if_pos hd, hσvw]
  have hinvw'v : Function.invFun (fFanPairExt 0 V E) (w', v) = (u, w') := by
    rw [yk_invFunFFanPairExt_apply hfan (w', v), if_pos hw'v1, hσw'v]
  show dist (fFanPairExt 0 V E (v, w)).2
      (Function.invFun (fFanPairExt 0 V E) (fFanPairExt 0 V E (v, w))).1
    = dist (Function.invFun (fFanPairExt 0 V E) (v, w)).2
        (Function.invFun (fFanPairExt 0 V E)
          (Function.invFun (fFanPairExt 0 V E) (v, w))).1
  rw [hx0, hinvwu, hinvvw, hinvw'v]
  exact dist_comm _ _

/-! ## §2b HOL `quad_diags_imp` (`lp_main_estimate.vhl:227`) -/

/-- HOL `quad_diags_imp` (`lp_main_estimate.vhl:227`, via `v_prime4_eq` +
`e_prime` membership + `face4_eq`): on a 4-dart face, two distinct points of
`v_prime` that are not joined by an `e_prime` edge must form one of the two
diagonals `{w, σ_v w}` / `{v, σ_{w'} v}`. -/
theorem quad_diags_imp {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h4 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 4)
    {a b : V3} (hab : a ≠ b)
    (ha : a ∈ vPrime_p2 V ((hypermapOfFanTl V E hfan).face (v, w)))
    (hb : b ∈ vPrime_p2 V ((hypermapOfFanTl V E hfan).face (v, w)))
    (hne : {a, b} ∉ ePrime_p2 E ((hypermapOfFanTl V E hfan).face (v, w))) :
    ((a, b) = (w, inverse1SigmaFan 0 V E (inverse1SigmaFan 0 V E w v) w) ∨
      (a, b) = (inverse1SigmaFan 0 V E (inverse1SigmaFan 0 V E w v) w, w)) ∨
    ((a, b) = (v, inverse1SigmaFan 0 V E w v) ∨
      (a, b) = (inverse1SigmaFan 0 V E w v, v)) := by
  classical
  set u : V3 := inverse1SigmaFan 0 V E w v with hu
  set w' : V3 := inverse1SigmaFan 0 V E u w with hw'
  obtain ⟨hFace, hwu1, huw'1, hw'v1, -, -, -, -, -, -⟩ := fan4_cycle hfan hd h4
  rw [← hu, ← hw'] at hFace
  have hvwf : (v, w) ∈ (hypermapOfFanTl V E hfan).face (v, w) := by
    rw [hFace]; simp
  have hwuf : (w, u) ∈ (hypermapOfFanTl V E hfan).face (v, w) := by
    rw [hFace]; simp
  have huw'f : (u, w') ∈ (hypermapOfFanTl V E hfan).face (v, w) := by
    rw [hFace]; simp
  have hw'vf : (w', v) ∈ (hypermapOfFanTl V E hfan).face (v, w) := by
    rw [hFace]; simp
  have hvwE : {v, w} ∈ E := hd
  have hwuE : {w, u} ∈ E := hwu1
  have huw'E : {u, w'} ∈ E := huw'1
  have hw'vE : {w', v} ∈ E := hw'v1
  have e_vw : {v, w} ∈ ePrime_p2 E ((hypermapOfFanTl V E hfan).face (v, w)) :=
    ⟨v, w, rfl, hvwE, hvwf⟩
  have e_wv : {w, v} ∈ ePrime_p2 E ((hypermapOfFanTl V E hfan).face (v, w)) := by
    rw [Set.pair_comm]; exact e_vw
  have e_wu : {w, u} ∈ ePrime_p2 E ((hypermapOfFanTl V E hfan).face (v, w)) :=
    ⟨w, u, rfl, hwuE, hwuf⟩
  have e_uw : {u, w} ∈ ePrime_p2 E ((hypermapOfFanTl V E hfan).face (v, w)) := by
    rw [Set.pair_comm]; exact e_wu
  have e_uw' : {u, w'} ∈ ePrime_p2 E ((hypermapOfFanTl V E hfan).face (v, w)) :=
    ⟨u, w', rfl, huw'E, huw'f⟩
  have e_w'u : {w', u} ∈ ePrime_p2 E ((hypermapOfFanTl V E hfan).face (v, w)) := by
    rw [Set.pair_comm]; exact e_uw'
  have e_w'v : {w', v} ∈ ePrime_p2 E ((hypermapOfFanTl V E hfan).face (v, w)) :=
    ⟨w', v, rfl, hw'vE, hw'vf⟩
  have e_vw' : {v, w'} ∈ ePrime_p2 E ((hypermapOfFanTl V E hfan).face (v, w)) := by
    rw [Set.pair_comm]; exact e_w'v
  have haMem : a = v ∨ a = w ∨ a = u ∨ a = w' := by
    have ha' := ha
    rw [hFace] at ha'
    simp only [vPrime_p2, Set.mem_setOf_eq] at ha'
    obtain ⟨-, y, hy⟩ := ha'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hy
    rcases hy with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hbMem : b = v ∨ b = w ∨ b = u ∨ b = w' := by
    have hb' := hb
    rw [hFace] at hb'
    simp only [vPrime_p2, Set.mem_setOf_eq] at hb'
    obtain ⟨-, y, hy⟩ := hb'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hy
    rcases hy with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  rcases haMem with rfl | rfl | rfl | rfl <;>
    rcases hbMem with rfl | rfl | rfl | rfl
  all_goals
    first
    | exact absurd rfl hab
    | exact Or.inl (Or.inl rfl)
    | exact Or.inl (Or.inr rfl)
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)
    | exact absurd e_vw hne
    | exact absurd e_wv hne
    | exact absurd e_wu hne
    | exact absurd e_uw hne
    | exact absurd e_uw' hne
    | exact absurd e_w'u hne
    | exact absurd e_w'v hne
    | exact absurd e_vw' hne

/-! ## §3 Axiom probes -/


end Kepler.Text.LP.GeoCore.Quad
