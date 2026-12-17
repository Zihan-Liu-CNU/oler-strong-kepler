/-
  Kepler.Text.LP.GeoCore.LpGeoPoint — the U1 geometric point and the main
  row (CK1c), lane `lp-u1-geoport-w1` (2026-12-08).

  Contents:
  * §1 the fan-side quantity definitions of `lp_ineqs_defs.hl:8-31` as
    verbatim Lean mirrors (`lp*Fan`; the y-family reuses the landed
    `Kepler.Text.TameLp.y*Fan` defs) — all abs-wrapped quantities keep the
    HOL wrappers, so nonnegativity is definitional;
  * §2 the list-side composition `X_list (g,fan) = X_fan ∘ g`
    (`lp_ineqs_defs.hl:60-64`) as the X-point `lpGeoPoint`: dart-indexed
    quantities at `g d`, node-indexed at `h x`, face-indexed at the fan face
    of the representative dart of graph face `i`;
  * §3 `NonnegX (lpGeoPoint …)` — definitional (abs/norm/dist/products);
  * §4 **MainSat** (`lnsum_ineq`, `lp_ineqs_proofs.vhl:376-383`): the
    contravening `scriptL V > 12` conjunct transports over the node
    bijection `h` to `12 ≤ LnSumX ⟨L⟩ (lpGeoPoint …)` — the HOL proof's
    `list_sum (list_of_elements L) (ln_list h) = scriptL V` step
    (`ln_list h = ln_fan ∘ h`, `BIJ_SUM bij_h`, `ln_fan` = `lmfun ∘ norm/2`).

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`; axiom probes at
  the bottom.
-/
module

public import Kepler.LP.GeoCore.LpIsoBridge
public import Kepler.LP.Model.FamIndex

@[expose] public section

set_option maxHeartbeats 1000000

namespace Kepler.Text.LP.GeoCore.Point

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (listOfDarts GoodList)
open Kepler.Graphs
open Kepler.Text.LP.G5
open Classical

/-! ## §1 The fan-side quantity definitions (`lp_ineqs_defs.hl` mirrors) -/

/-- HOL `const1`（sphere.hl:197 `sol_y 2 2 2 2 2 2 / pi`）的 LP 形：
`sol0 / pi`（`PackingAuto2.sol0`）。 -/
noncomputable def lpConst1 : ℝ := sol0 / Real.pi

/-- HOL `yn_fan`（lp_ineqs_defs.hl:14）：节点范数。 -/
noncomputable def lpynFan (v : V3) : ℝ := ‖v‖

/-- HOL `ln_fan`（lp_ineqs_defs.hl:15）：`lmfun (yn_fan v / 2)`。 -/
noncomputable def lplnFan (v : V3) : ℝ := lmfun (lpynFan v / 2)

/-- HOL `rho_fan`（lp_ineqs_defs.hl:13）：abs 包裹（非负定义性）。 -/
noncomputable def lprhoFan (v : V3) : ℝ :=
  |1 + lpConst1 * (1 - lplnFan v)|

/-- HOL `ye_fan`（lp_ineqs_defs.hl:16）：dart 二元组距离。 -/
noncomputable def lpyeFan (d : V3 × V3) : ℝ := dist d.1 d.2

/-- HOL `rhazim_fan`（lp_ineqs_defs.hl:25）：abs 系数 × azim_dart。
ERRATA（CK1d，2026-12-08）：初版误写 `lmfun ‖d.1‖`；HOL `h_dart x =
norm (FST x) / 2`（tame_defs.hl:272），已改 `lmfun (‖d.1‖ / 2)`。 -/
noncomputable def lprhazimFan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  |1 + lpConst1 * (1 - lmfun (‖d.1‖ / 2))| * azimDart V E d

/-- HOL `azim2_fan`（lp_ineqs_defs.hl:8）。 -/
noncomputable def lpazim2Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  azimDart V E (fFanPairExt 0 V E d)

/-- HOL `azim3_fan`（lp_ineqs_defs.hl:9）。 -/
noncomputable def lpazim3Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  azimDart V E (Function.invFun (fFanPairExt 0 V E) d)

/-- HOL `rhazim2_fan`（lp_ineqs_defs.hl:26）。 -/
noncomputable def lprhazim2Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  lprhazimFan V E (fFanPairExt 0 V E d)

/-- HOL `rhazim3_fan`（lp_ineqs_defs.hl:27）。 -/
noncomputable def lprhazim3Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  lprhazimFan V E (Function.invFun (fFanPairExt 0 V E) d)

/-- HOL `sol_fan`（lp_ineqs_defs.hl:30）：`abs (sum f (azim − pi) + 2 pi)`。
面有限性折算同 `scriptL`（无限支撑取 0）。 -/
noncomputable def lpsolFan (V : Set V3) (E : Set (Set V3)) (f : Set (V3 × V3)) : ℝ :=
  if hf : f.Finite then
    |(∑ d ∈ hf.toFinset, azimDart V E d) - (f.ncard : ℝ) * Real.pi + 2 * Real.pi|
  else 0

/-- HOL `tau_fan`（lp_ineqs_defs.hl:31）：`abs (tauVEF (V,E,f))`；
Lean 载体用 `tauVEF_p2`（TameLp 的 localization 形）。 -/
noncomputable def lptauFan (V : Set V3) (E : Set (Set V3)) (f : Set (V3 × V3)) : ℝ :=
  |tauVEF_p2 V E f|

/-! ## §2 The list-side composition — the X point -/

/-- Graph face `i` 的代表 dart（face 循环表首项；空面缺省 (0,0)）。 -/
def repDart (gdata : GraphData) (i : Nat) : Nat × Nat :=
  (GraphData.listPairs (gdata.faces.getD i [])).getD 0 (0, 0)

/-- 图面 `i` 在 fan 超映射侧的像面：代表 dart 经 `g` 运输后的 face 轨道
（HOL `tau_list`/`sol_list` 的 `IMAGE g` 组合的 Lean 形）。 -/
noncomputable def lpFanFace (V : Set V3) (E : Set (Set V3))
    (hfan : FAN 0 V E) (g : ℕ × ℕ → V3 × V3) (gdata : GraphData) (i : Nat) :
    Set (V3 × V3) :=
  (hypermapOfFanTl V E hfan).face (g (repDart gdata i))

/-- HOL `tau_list (g,fan) = tau_fan fan ∘ IMAGE g` 的逐下标形。 -/
noncomputable def lptauList (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E)
    (g : ℕ × ℕ → V3 × V3) (gdata : GraphData) (i : Nat) : ℝ :=
  lptauFan V E (lpFanFace V E hfan g gdata i)

/-- HOL `sol_list (g,fan) = sol_fan fan ∘ IMAGE g` 的逐下标形。 -/
noncomputable def lpsolList (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E)
    (g : ℕ × ℕ → V3 × V3) (gdata : GraphData) (i : Nat) : ℝ :=
  lpsolFan V E (lpFanFace V E hfan g gdata i)

/-- **几何见证点**（HOL `X_list (g,fan) = X_fan ∘ g` / `X_list h = X_fan ∘ h`
的 X 点形态）：dart 下标量在 `g d`、节点下标量在 `h x`、面下标量在
`lpFanFace i`。CK2/CK3 的全族供给消费同一点。 -/
noncomputable def lpGeoPoint (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E)
    (g : ℕ × ℕ → V3 × V3) (h : ℕ → V3) (gdata : GraphData) : LpPointX := fun v =>
  match v with
  | .inl (.azim d) => azimDart V E (g d)
  | .inl (.rhazim d) => lprhazimFan V E (g d)
  | .inl (.rho x) => lprhoFan (h x)
  | .inl (.tau i) => lptauList V E hfan g gdata i
  | .inl (.ln x) => lplnFan (h x)
  | .inl (.yn x) => lpynFan (h x)
  | .inl (.ye d) => lpyeFan (g d)
  | .inl (.sol i) => lpsolList V E hfan g gdata i
  | .inl (.y1 d) => y1Fan (g d)
  | .inl (.y2 d) => y2Fan (g d)
  | .inl (.y3 d) => y3Fan V E (g d)
  | .inl (.y4 d) => y4Fan V E (g d)
  | .inl (.y5 d) => y5Fan V E (g d)
  | .inl (.y6 d) => y6Fan (g d)
  | .azim2 d => lpazim2Fan V E (g d)
  | .azim3 d => lpazim3Fan V E (g d)
  | .rhazim2 d => lprhazim2Fan V E (g d)
  | .rhazim3 d => lprhazim3Fan V E (g d)
  | .y8 d => y8Fan V E (g d)
  | .y9 d => y9Fan V E (g d)

/-! ## §3 Nonnegativity (definitional) -/

/-- `azimDart` 非负（常值支 `2π`，`azimFan` 支由 `azim_nonneg`）。 -/
theorem azimDart_nonneg (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    0 ≤ azimDart V E d := by
  show 0 ≤ (if d.1 = d.2 then (2 : ℝ) * Real.pi
    else (if (setOfEdge d.1 V E).ncard > 1 then azim 0 d.1 d.2 (sigmaFan 0 V E d.1 d.2)
      else (2 : ℝ) * Real.pi))
  split
  · positivity
  · split
    · exact azim_nonneg _ _ _ _
    · positivity

/-- `lmfun` 非负（`h0 = 1.26 > 1`）。 -/
theorem lmfun_nonneg (t : ℝ) : 0 ≤ lmfun t := by
  unfold lmfun
  split
  · rename_i hle
    have hh0 : (0:ℝ) < h0 - 1 := by
      have : h0 = 1.26 := rfl
      norm_num [this]
    exact div_nonneg (by linarith) (le_of_lt hh0)
  · exact le_refl 0

/-- **CK1c 非负性**：见证点处处非负（§1 全部量定义性非负）。 -/
theorem nonnegX_lpGeoPoint (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E)
    (g : ℕ × ℕ → V3 × V3) (h : ℕ → V3) (gdata : GraphData) :
    NonnegX (lpGeoPoint V E hfan g h gdata) := by
  intro v
  match v with
  | .inl (.azim d) =>
      show 0 ≤ azimDart V E (g d)
      exact azimDart_nonneg V E (g d)
  | .inl (.rhazim d) =>
      show 0 ≤ |1 + lpConst1 * (1 - lmfun (‖(g d).1‖ / 2))| * azimDart V E (g d)
      exact mul_nonneg (abs_nonneg _) (azimDart_nonneg V E (g d))
  | .inl (.rho x) =>
      show 0 ≤ |1 + lpConst1 * (1 - lmfun (‖h x‖ / 2))|
      exact abs_nonneg _
  | .inl (.tau i) =>
      show 0 ≤ |tauVEF_p2 V E (lpFanFace V E hfan g gdata i)|
      exact abs_nonneg _
  | .inl (.ln x) =>
      show 0 ≤ lmfun (‖h x‖ / 2)
      exact lmfun_nonneg _
  | .inl (.yn x) =>
      show 0 ≤ ‖h x‖
      exact norm_nonneg _
  | .inl (.ye d) =>
      show 0 ≤ dist (g d).1 (g d).2
      exact dist_nonneg
  | .inl (.sol i) =>
      show 0 ≤ lpsolFan V E (lpFanFace V E hfan g gdata i)
      unfold lpsolFan
      split
      · exact abs_nonneg _
      · exact le_refl 0
  | .inl (.y1 d) =>
      show 0 ≤ ‖(g d).1‖
      exact norm_nonneg _
  | .inl (.y2 d) =>
      show 0 ≤ ‖(g d).2‖
      exact norm_nonneg _
  | .inl (.y3 d) =>
      show 0 ≤ ‖(Function.invFun (fFanPairExt 0 V E) (g d)).1‖
      exact norm_nonneg _
  | .inl (.y4 d) =>
      show 0 ≤ dist (fFanPairExt 0 V E (g d)).1 (fFanPairExt 0 V E (g d)).2
      exact dist_nonneg
  | .inl (.y5 d) =>
      show 0 ≤ dist (Function.invFun (fFanPairExt 0 V E) (g d)).1
        (Function.invFun (fFanPairExt 0 V E) (g d)).2
      exact dist_nonneg
  | .inl (.y6 d) =>
      show 0 ≤ dist (g d).1 (g d).2
      exact dist_nonneg
  | .azim2 d =>
      show 0 ≤ azimDart V E (fFanPairExt 0 V E (g d))
      exact azimDart_nonneg V E _
  | .azim3 d =>
      show 0 ≤ azimDart V E (Function.invFun (fFanPairExt 0 V E) (g d))
      exact azimDart_nonneg V E _
  | .rhazim2 d =>
      show 0 ≤ |1 + lpConst1 * (1 - lmfun (‖(fFanPairExt 0 V E (g d)).1‖ / 2))|
        * azimDart V E (fFanPairExt 0 V E (g d))
      exact mul_nonneg (abs_nonneg _) (azimDart_nonneg V E _)
  | .rhazim3 d =>
      show 0 ≤ |1 + lpConst1 * (1 - lmfun (‖(Function.invFun (fFanPairExt 0 V E) (g d)).1‖ / 2))|
        * azimDart V E (Function.invFun (fFanPairExt 0 V E) (g d))
      exact mul_nonneg (abs_nonneg _) (azimDart_nonneg V E _)
  | .y8 d =>
      show 0 ≤ y5Fan V E (Function.invFun (fFanPairExt 0 V E) (g d))
      exact dist_nonneg
  | .y9 d =>
      show 0 ≤ dist (fFanPairExt 0 V E (g d)).1 (fFanPairExt 0 V E (g d)).2
      exact dist_nonneg

/-! ## §4 Sum-transfer kit for the main row -/

/-- `lsumR` 在无重复列表上的 Finset 和形。 -/
theorem lsumR_map_toFinset {α : Type} [DecidableEq α] (l : List α) (F : α → ℝ)
    (hl : l.Nodup) : lsumR (l.map F) = ∑ x ∈ l.toFinset, F x := by
  induction l with
  | nil => simp [lsumR]
  | cons a t ih =>
    obtain ⟨hat, hnod⟩ := List.pairwise_cons.mp hl
    have hat2 : a ∉ t.toFinset := fun hmem =>
      hat _ (List.mem_toFinset.mp hmem) rfl
    simp only [lsumR, List.map_cons, List.toFinset_cons, Finset.sum_insert hat2,
      ih (by exact hnod)]

/-- keep-last 去重的成员引理：`x ∈ elements.go l ↔ x ∈ l`。 -/
theorem mem_elements_go {x : Nat} : ∀ l : List Nat,
    x ∈ GraphData.elements.go l ↔ x ∈ l := by
  intro l
  induction l with
  | nil => simp [GraphData.elements.go]
  | cons a t ih =>
    simp only [GraphData.elements.go]
    split
    · rename_i ha
      constructor
      · intro hmem; exact List.mem_cons_of_mem a (ih.mp hmem)
      · intro h
        rcases List.mem_cons.mp h with rfl | hx
        · exact ih.mpr ha
        · exact ih.mpr hx
    · rename_i ha
      constructor
      · intro h
        rcases List.mem_cons.mp h with rfl | hx
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih.mp hx)
      · intro h
        rcases List.mem_cons.mp h with rfl | hx
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih.mpr hx)

/-- `elements` 的成员引理：`x ∈ g.elements ↔ x ∈ g.faces.flatten`。 -/
theorem mem_elements {gdata : GraphData} {x : Nat} :
    x ∈ gdata.elements ↔ x ∈ gdata.faces.flatten := by
  show x ∈ GraphData.elements.go gdata.faces.flatten ↔ _
  exact mem_elements_go _

/-- keep-last 去重无重复。 -/
theorem go_nodup : ∀ l : List Nat, (GraphData.elements.go l).Nodup := by
  intro l
  induction l with
  | nil => simp [GraphData.elements.go]
  | cons a t ih =>
    simp only [GraphData.elements.go]
    split
    · exact ih
    · rename_i ha
      refine List.nodup_cons.mpr ⟨fun hmem => ha ((mem_elements_go (l := t)).mp hmem), ih⟩

/-- `elements` 无重复。 -/
theorem nodup_elements (gdata : GraphData) : gdata.elements.Nodup :=
  go_nodup gdata.faces.flatten

/-- 列表 ↔ 集合成员互译下的 `BijOn` 搬运。 -/
theorem bijOn_toFinset_transport {α β : Type} [DecidableEq α] {F : α → β}
    {l : List α} {s₁ : Set α} {s₂ : Set β}
    (hl : ∀ x, x ∈ l ↔ x ∈ s₁) (h : Set.BijOn F s₁ s₂) :
    Set.BijOn F (↑l.toFinset : Set α) s₂ := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact h.mapsTo ((hl _).mp (List.mem_toFinset.mp hx))
  · intro a ha b hb hEq
    exact h.injOn ((hl _).mp (List.mem_toFinset.mp ha))
      ((hl _).mp (List.mem_toFinset.mp hb)) hEq
  · intro y hy
    obtain ⟨x, hx, hfx⟩ := h.surjOn hy
    exact ⟨x, List.mem_toFinset.mpr ((hl _).mpr hx), hfx⟩

/-- `lsumR` 经双射的集合和搬运（无重复列表 → 有限集合像）。 -/
theorem lsumR_bijOn {α β : Type} [DecidableEq α] [DecidableEq β]
    (F : β → ℝ) (f : α → β) (l : List α) (hl : l.Nodup) (s : Set β)
    (hbij : Set.BijOn f (↑l.toFinset : Set α) s) (hfin : s.Finite) :
    ∑ x ∈ l.toFinset, F (f x) = ∑ v ∈ hfin.toFinset, F v := by
  have hinj : Set.InjOn f (↑l.toFinset : Set α) := fun a ha b hb heq =>
    hbij.injOn ha hb heq
  have himgset : Set.image f (↑l.toFinset : Set α) = s := by
    ext v
    constructor
    · rintro ⟨x, hx, hfx⟩
      exact hfx ▸ hbij.mapsTo hx
    · intro hv
      obtain ⟨x, hx, hfx⟩ := hbij.surjOn hv
      exact ⟨x, hx, hfx⟩
  have hfeq : l.toFinset.image f = hfin.toFinset := by
    ext v
    rw [Finset.mem_image, hfin.mem_toFinset, ← himgset, Set.mem_image]
    exact Iff.rfl
  rw [← Finset.sum_image (s := l.toFinset) (g := f) (f := F) hinj, hfeq]

/-! ## §5 MainSat — the lnsum row (`lnsum_ineq`, `lp_ineqs_proofs.vhl:376`) -/

/-- `lsumR_bijOn` 的使用形：元素表（无重复）经 `h` 的集合双射到 `V`。 -/
theorem sum_elements_bijOn {V : Set V3} (h : ℕ → V3) {L : fgraph ℕ}
    (hbij : Set.BijOn h (Kepler.Text.TameLp.elementsOfList L) V)
    (hVfin : V.Finite) :
    ∑ x ∈ (GraphData.elements ⟨L⟩).toFinset, lmfun (‖h x‖ / 2)
      = ∑ v ∈ hVfin.toFinset, lmfun (‖v‖ / 2) := by
  -- 成员集互译：elements ⟨L⟩ ↔ flatten(⟨L⟩.faces) = flatten L ↔ listOfElements L
  have hl : ∀ x : Nat,
      x ∈ GraphData.elements ⟨L⟩ ↔ x ∈ Kepler.Text.TameLp.elementsOfList L := by
    intro x
    show x ∈ GraphData.elements ⟨L⟩ ↔ x ∈ L.flatten.eraseDups
    -- elements ↔ flatten(⟨L⟩.faces) = flatten L（⟨L⟩.faces 定义性 = L）
    have h1 : x ∈ GraphData.elements ⟨L⟩ ↔ x ∈ ((⟨L⟩ : GraphData).faces.flatten) :=
      mem_elements
    rw [h1]
    have hfaces : ((⟨L⟩ : GraphData).faces.flatten) = L.flatten := rfl
    rw [hfaces]
    exact (List.mem_eraseDups (a := x) (l := L.flatten)).symm
  have hbij2 : Set.BijOn h
      (↑(GraphData.elements ⟨L⟩).toFinset : Set ℕ) V :=
    bijOn_toFinset_transport (F := h) hl hbij
  exact lsumR_bijOn (F := fun v => lmfun (‖v‖ / 2)) (f := h)
    (GraphData.elements ⟨L⟩) (nodup_elements ⟨L⟩) V hbij2 hVfin

/-- **CK1c 主件**：见证点的主行和恒等于 `scriptL V`
（HOL `lnsum_ineq` 证明里的 `list_sum (list_of_elements L) (ln_list h) =
scriptL V` 步：`ln_list h = ln_fan ∘ h`、`BIJ_SUM bij_h`、`ln_fan` =
`lmfun ∘ (norm / 2)`）。 -/
theorem lnSumX_geo_eq_scriptL {V : Set V3} {E : Set (Set V3)} {hfan : FAN 0 V E}
    {L : fgraph ℕ} (g : ℕ × ℕ → V3 × V3) (h : ℕ → V3)
    (hbij : Set.BijOn h (Kepler.Text.TameLp.elementsOfList L) V)
    (hVfin : V.Finite) :
    LnSumX ⟨L⟩ (lpGeoPoint V E hfan g h ⟨L⟩) = scriptL V := by
  have hsum : LnSumX ⟨L⟩ (lpGeoPoint V E hfan g h ⟨L⟩)
      = ∑ x ∈ (GraphData.elements ⟨L⟩).toFinset, lmfun (‖h x‖ / 2) := by
    rw [LnSumX, lsumR_map_toFinset _ _ (nodup_elements ⟨L⟩)]
    refine Finset.sum_congr rfl fun x _ => ?_
    show lpGeoPoint V E hfan g h ⟨L⟩ (.inl (.ln x)) = lmfun (‖h x‖ / 2)
    rfl
  rw [hsum, sum_elements_bijOn h hbij hVfin]
  unfold scriptL
  rw [dif_pos hVfin]

/-- **MainSat 供给**（`lnsum_ineq` 的完整移植）：`Contravening` 的
`scriptL V > 12` 合取项经主件搬运 ⟹ 见证点满足主行。 -/
theorem mainSatX_of_contravening {V : Set V3} {hfan : FAN 0 V (Kepler.Assembly.ESTD V)}
    {L : fgraph ℕ} (g : ℕ × ℕ → V3 × V3) (h : ℕ → V3)
    (hbij : Set.BijOn h (Kepler.Text.TameLp.elementsOfList L) V)
    (hVfin : V.Finite) (hc : Kepler.Assembly.Contravening V) :
    MainSatX ⟨L⟩ (lpGeoPoint V (Kepler.Assembly.ESTD V) hfan g h ⟨L⟩) := by
  have hsum := lnSumX_geo_eq_scriptL (V := V) (E := Kepler.Assembly.ESTD V)
    (hfan := hfan) (L := L) g h hbij hVfin
  rw [MainSatX, hsum]
  have h12 : (12 : ℝ) < Kepler.Assembly.scriptL V := hc.2.2.1
  exact le_of_lt h12

/-! ## §6 Axiom probes -/


end Kepler.Text.LP.GeoCore.Point
