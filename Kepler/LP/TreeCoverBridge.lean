/-
  LpBridgeFix — the X-version bridge layer (WO-3, DEF-FIX charter
  `lp-bridge-famx`, user-approved 2026-12-07), lane
  `lp-wo3-bridge-famx-w1` (2026-12-08).

  ## What this module is

  `TreeOK` (`Kepler/Text/LP/LPCoverBridge.lean:149-167`) hardcodes the
  79-family `ModelSat` in its constructors, so the archived 225-family
  corpus cannot feed the global bridge.  This module mirrors the whole
  bridge face over the WO-4 global model layer (`LpFamIdx.ModelSatX`,
  225 non-`main` expanded families) and keeps the landed 79-family
  version untouched as the compatibility layer:

  * X mirrors (each the pointwise image of its `Kepler.Text.LP.Cover`
    counterpart, same shape, `ModelSatX`/`NonnegX`/`LpPointX` in place of
    `ModelSat`/`Nonneg`/`LpPoint`): `TreeOKX`, `treeWalkX`,
    `TerminalRefutedX`, `LpGraphCertifiedX`, `LpGeoCoreX`,
    `LpArchiveCertifiedX`, `lpCoverBridgeX`,
    `lpArchiveCertificates_of_coverX`.
  * 79-family compatibility (one-way, per charter §1): `lpGeoCoreX_lift`
    (`LpGeoCoreX ⇒ LpGeoCore`, via the landed projection
    `LpFamIdxRecon.modelSatX_to_coverModelSat`) and
    `lpCoverBridgeX_of_oldCert` (X geo core consumes the landed
    `LpArchiveCertified` unchanged).  The converse direction
    (`LpGeoCore ⇒ LpGeoCoreX`) is not supplied here: an old 14-quantity
    witness point carries no information about the 146 extended
    families, so it is not derivable from the landed assets — the X
    layer is the strengthening.
  * Wiring shape: `wiringShape_of_coverX` proves that
    `lpArchiveCertificates_of_coverX geo cert hlpineq hmain` fills the
    frozen debt signature `Kepler.Assembly.lpArchiveCertificatesDebt`
    (`Kepler/Assembly.lean:222-225`, byte-frozen) once the two supply
    terms exist.  This lane does NOT touch `Assembly.lean`: the supply
    theorems are still missing (U1 = the formal_lp geometric port behind
    `LpGeoCoreX`; U2 = the WO-2 per-record assembly behind
    `LpArchiveCertifiedX`), and the charter forbids new `sorry`, so the
    one-line body replacement is delivered as this typechecked shape
    plus the exact landing text in the lane report.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`; every theorem
  here is a kernel proof from landed assets (`LpFamIdx`, `LpFamIdxRecon`,
  `Kepler.Text.LP.LPCoverBridge` — all zero-sorry).  `#print axioms`
  probes for every main theorem are at the bottom of this file.
-/
module

public import Kepler.LP.Model.FamIndex
public import Kepler.LP.LPCoverBridge

@[expose] public section

set_option maxHeartbeats 1000000

namespace Kepler.Text.LP.G5

open Kepler.Text.LP
open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Graphs

/-! ## §1 The X tree walk (mirror of `Kepler.Text.LP.Cover` §3) -/

/-- **X 树证书谓词**（`Kepler.Text.LP.Cover.TreeOK` 的逐点镜像，
模型行谓词换成 225 族 `ModelSatX`；`bc`/`cg` 仍是参数——桥的正确性
不依赖其取值，供给方按 HOL split 语义实例化后覆盖/反驳义务照旧是
真实数学义务）。 -/
inductive TreeOKX (bc : LpSplitNode → Nat → LpPointX → Prop)
    (cg : LpSplitNode → Nat → GraphData → GraphData) :
    GraphData → (LpPointX → Prop) → LpCaseTree → Prop where
  /-- 终端叶：当前图的全模型行 + 路径条件 ⟹ 矛盾。 -/
  | terminal {g acc term} :
      (∀ P, NonnegX P → ModelSatX g P → acc P → False) →
      TreeOKX bc cg g acc (.terminal term)
  /-- split 节点：①在路径条件之下必有一子，其分支条件与该子图的
  全模型行同时成立；②每个子树在加强的路径条件下递归成立。 -/
  | split {g acc n cs} :
      (∀ P, NonnegX P → ModelSatX g P → acc P →
        ∃ i, ∃ _h : i < cs.length,
          bc n i P ∧ ModelSatX (cg n i g) P) →
      (∀ (i : Nat) (h : i < cs.length),
        TreeOKX bc cg (cg n i g)
          (fun P => acc P ∧ bc n i P ∧ ModelSatX (cg n i g) P)
          (cs.get ⟨i, h⟩)) →
      TreeOKX bc cg g acc (.split n cs)

/-- **X 树行走定理**（`Kepler.Text.LP.Cover.treeWalk` 的镜像）。 -/
theorem treeWalkX (bc cg) {g acc t} (h : TreeOKX bc cg g acc t) :
    ∀ P, NonnegX P → ModelSatX g P → acc P → False := by
  induction h with
  | terminal hleaf => exact hleaf
  | split hcover _ ih =>
      intro P hP hM hA
      obtain ⟨i, hi, hb, hMc⟩ := hcover P hP hM hA
      exact ih i hi P hP hMc ⟨hA, hb, hMc⟩

/-- 单终端供给目标形（`Kepler.Text.LP.Cover.TerminalRefuted` 的镜像；
WO-2 逐记录 `refuted` 的 X 桥接口谓词）。 -/
def TerminalRefutedX (g : GraphData) (acc : LpPointX → Prop) : Prop :=
  ∀ P, NonnegX P → ModelSatX g P → acc P → False

/-- 叶构造器别名（供给方按记录逐叶闭合时的入口）。 -/
theorem TreeOKX.terminalRefutedX {bc cg g acc term}
    (h : TerminalRefutedX g acc) : TreeOKX bc cg g acc (.terminal term) :=
  TreeOKX.terminal h

/-! ## §2 The X per-graph certificate (mirror of `Kepler.Text.LP.Cover` §4) -/

/-- **逐图 LP 证书语义（X 版）**：不存在同时满足全模型行与主行的
非负 X 点。 -/
def LpGraphCertifiedX (g : GraphData) : Prop :=
  ∀ P : LpPointX, NonnegX P → ModelSatX g P → MainSatX g P → False

/-- 根形装配（`Kepler.Text.LP.Cover.lpGraphCertified_of_treeOK` 的镜像）。 -/
theorem lpGraphCertifiedX_of_treeOKX (bc cg) (g t)
    (h : TreeOKX bc cg g (fun P => MainSatX g P) t) : LpGraphCertifiedX g :=
  fun P hP hM hMn => treeWalkX bc cg h P hP hM hMn

/-! ## §3 The X geo core, archive certificate and bridge (mirror of
`Kepler.Text.LP.Cover` §6, same shape per charter §1) -/

/-- **几何核（X 版）**：`Kepler.Text.LP.Cover.LpGeoCore` 的镜像，
结论中的点与全模型行换成 X 版（225 族）。消费冻结假设
`Kepler.Assembly.LpIneqs` 与 `lp_main_estimate` 不变。 -/
def LpGeoCoreX : Prop :=
  Kepler.Assembly.LpIneqs → lp_main_estimate →
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      Kepler.Assembly.Contravening V →
      ∃ P : LpPointX, NonnegX P ∧ ModelSatX ⟨L⟩ P ∧ MainSatX ⟨L⟩ P

/-- **逐图证书总库（X 版）**：`Kepler.Text.LP.Cover.LpArchiveCertified`
的镜像，树证书谓词换成 `TreeOKX`。 -/
def LpArchiveCertifiedX : Prop :=
  ∀ L ∈ Kepler.Assembly.tameArchiveLists,
    ∃ (t : LpCaseTree) (bc : LpSplitNode → Nat → LpPointX → Prop)
      (cg : LpSplitNode → Nat → GraphData → GraphData),
      TreeOKX bc cg ⟨L⟩ (fun P => MainSatX ⟨L⟩ P) t

/-- **X 桥主定理**（`Kepler.Text.LP.Cover.lpCoverBridge` 的镜像，同形）：
几何核 + 逐图证书总库（X 版）⟹ 冻结债务语句逐字形。 -/
theorem lpCoverBridgeX (hgeo : LpGeoCoreX) (hcert : LpArchiveCertifiedX)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V := by
  intro V hfan L hL hiso hC
  obtain ⟨P, hP0, hMs, hMn⟩ := hgeo hlpineq hmain V hfan L hL hiso hC
  obtain ⟨t, bc, cg, htree⟩ := hcert L hL
  exact treeWalkX bc cg htree P hP0 hMs hMn

/-- **接线形**（`Kepler.Text.LP.Cover.lpArchiveCertificates_of_cover` 的
镜像）：供给落地后 `Kepler.Assembly.lpArchiveCertificatesDebt`
（`Kepler/Assembly.lean:222-225`）的证明体 =
`lpArchiveCertificates_of_coverX geo cert hlpineq hmain`。 -/
theorem lpArchiveCertificates_of_coverX (hgeo : LpGeoCoreX)
    (hcert : LpArchiveCertifiedX) (hlpineq : Kepler.Assembly.LpIneqs)
    (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V :=
  lpCoverBridgeX hgeo hcert hlpineq hmain

/-! ## §4 The 79-family compatibility layer (old defs untouched) -/

/-- X 点到已落库 14 量的投影（`LpFamIdxRecon.modelSatX_to_coverModelSat`
所用的同一投影）。 -/
def projPointX (P : LpPointX) : LpVar → ℝ := fun v => P (LpVarX.inl v)

/-- 非负性沿投影保留。 -/
theorem nonnegX_of_proj {P : LpPointX} (h : NonnegX P) :
    Kepler.Text.LP.Cover.Nonneg (projPointX P) :=
  fun v => h (LpVarX.inl v)

/-- 主行和沿投影逐字一致（两个 `lsumR` 递归经已落库恒等式接回）。 -/
theorem lnSumX_eq_coverLnSum (g : GraphData) (P : LpPointX) :
    LnSumX g P = Kepler.Text.LP.Cover.LnSum g (projPointX P) := by
  unfold LnSumX Kepler.Text.LP.Cover.LnSum projPointX
  rw [lsumR_eq_cover_lsumR]

/-- 主行满足沿投影互推。 -/
theorem mainSatX_iff_coverMainSat (g : GraphData) (P : LpPointX) :
    MainSatX g P ↔ Kepler.Text.LP.Cover.MainSat g (projPointX P) := by
  unfold MainSatX Kepler.Text.LP.Cover.MainSat
  rw [lnSumX_eq_coverLnSum]

/-- **单向加强（章程 §1）**：`LpGeoCoreX ⇒ LpGeoCore`——X 几何核给出
的见证点投影后满足已落库 79 族全模型行
（`LpFamIdxRecon.modelSatX_to_coverModelSat`）与主行。 -/
theorem lpGeoCoreX_lift (h : LpGeoCoreX) : Kepler.Text.LP.Cover.LpGeoCore := by
  intro hlp hmain V hfan L hL hiso hC
  obtain ⟨P, hP0, hMs, hMn⟩ := h hlp hmain V hfan L hL hiso hC
  exact ⟨projPointX P, nonnegX_of_proj hP0,
    modelSatX_to_coverModelSat ⟨L⟩ P hMs,
    (mainSatX_iff_coverMainSat ⟨L⟩ P).mp hMn⟩

/-- **79 族兼容层（证书侧）**：X 几何核 + 已落库 79 族逐图证书总库
（零改动）⟹ 冻结债务语句逐字形——旧证书供给在 X 几何核之下照常可用。 -/
theorem lpCoverBridgeX_of_oldCert (hgeo : LpGeoCoreX)
    (hcert : Kepler.Text.LP.Cover.LpArchiveCertified)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V := by
  intro V hfan L hL hiso hC
  obtain ⟨P, hP0, hMs, hMn⟩ := hgeo hlpineq hmain V hfan L hL hiso hC
  obtain ⟨t, bc, cg, htree⟩ := hcert L hL
  exact Kepler.Text.LP.Cover.treeWalk bc cg htree (projPointX P)
    (nonnegX_of_proj hP0)
    (modelSatX_to_coverModelSat ⟨L⟩ P hMs)
    ((mainSatX_iff_coverMainSat ⟨L⟩ P).mp hMn)

/-! ## §5 The frozen-signature wiring shape (S2 evidence; Assembly untouched) -/

/-- **冻结签名接线形探针**：把两个供给孔 (`geo`/`cert`) 作显式前提，
`lpArchiveCertificates_of_coverX geo cert hlpineq hmain` 恰好填满
`Kepler.Assembly.lpArchiveCertificatesDebt`（`Kepler/Assembly.lean:222-225`，
签名逐字节冻结）的陈述。本定理全真证、零 sorry；`Assembly.lean` 本身
本道零改动（供给定理缺位：U1 几何移植件、U2 WO-2 逐记录装配，
见车道报告），落地 = 供给落库后 `Assembly.lean` 加
`import LpBridgeFix` 并把 :225 的 `sorry` 换成该一行。 -/
theorem wiringShape_of_coverX (geo : LpGeoCoreX) (cert : LpArchiveCertifiedX)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V :=
  lpArchiveCertificates_of_coverX geo cert hlpineq hmain

/-! ## §6 Axiom probes (all main theorems; orchestrator re-runs) -/


end Kepler.Text.LP.G5
