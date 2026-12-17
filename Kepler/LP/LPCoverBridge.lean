/-
  Kepler/Text/LP/LPCoverBridge — M-04 `LpCoverBridge`：LP 终端证书总库 →
  冻结债务 `lpArchiveCertificatesDebt` 的通用语义桥（载荷无关层；
  车道 semantic-close-chain-w1，2026-12-05）。

  ## 对象（HOL 规格，reference/flyspeck）

  HOL `Verify_all.verify_all`（`formal_lp/hypermap/verify_all.hl:1-129`）对
  19,715 张 tame 图逐图验证终端 LP 证书，结论形 =
  `lp_ineqs, lp_main_estimate, iso (hypermap_of_fan (V,ESTD V))
  (hypermap_of_list L) ⊢ contravening V ⇒ F`
  （`main/prove_flyspeck_lp.hl:1042-1063 verify_lp_certificate`）。Lean 侧
  冻结债务 = `Kepler.Assembly.lpArchiveCertificatesDebt`
  （`Kepler/Assembly.lean:222`）。本模块给出该债务的**通用语义桥**：
  两个显式语义前提（几何核 `LpGeoCore` + 逐图证书 `LpArchiveCertified`）
  推出冻结语句逐字形；两个前提的供给方案见下（§6 注记），本模块自身
  零 sorry、零新公理，全部定理内核真证。

  ## 结构

  * §1 ℝ 语义层：`LpPoint`（LP 变量到实数的赋值）+ 模型行满足 `mSatR`
    （G5 `ModelRow` 的 ℝ 读法；模型行是精度无关的，整数化只发生在
    记录证书的 Farkas 载荷侧）。
  * §2 模型实例集 `famIndices` + 全模型行满足 `ModelSat` + 主行
    `MainSat`（Σ ln ≥ 12；HOL `Lp_ineqs_proofs.lnsum_ineq`，
    lp_ineqs_proofs-compiled.hl:427-431：contravening ⇒
    12 ≤ list_sum (list_of_elements L) (ln_list h)）。
  * §3 终端树行走：`TreeOK`（逐节点覆盖 + 逐终端反驳的归纳谓词）+
    `treeWalk`（归纳定理）。覆盖条件 `bc` 与子图函数 `cg` 是**参数**：
    桥的正确性不依赖其取值；供给方必须按 HOL 十型 split 语义实例化
    （prove_flyspeck_lp.hl:880-902 分发表 + split3/4/5/6/218/236/225
    引理 :477-523 + split_list_hyp 子图延拓），见 §6。
  * §4 逐图证书语义 `LpGraphCertified` 与根形装配。
  * §5 冻结语句桥：`LpGeoCore`（HOL `contravening_lp_cond_alt`
    lp_ineqs_proofs-compiled.hl:407-416 + `lnsum_ineq` 的合并移植目标）、
    `LpArchiveCertified`（逐图 ∃ 证书树 + TreeOK）、`lpCoverBridge`。

  ## 供给方案（精确接口；均不在本模块内伪造）

  * `LpArchiveCertified` ← M-05（`lp-m05-pin-fleet-w1`，在飞）逐记录
    `LpTerminalCertifiedPinned` + W6Data 19,715 证书树 + 逐终端
    「Farkas 载荷 ⟹ TerminalRefuted」引理链：
    ① checkDualCMTF 弱对偶 soundness 的 ℝ 版（现库 ℚ 版
    `Kepler.LP.checkDualCMTF_sound`，ColMajor.lean:809）；
    ② 记录 ↔ 产物恒等（pin.lp = 该记录 recipe 发射的列主序 LP；
    LPCert.lean:52-60 在案 NEEDS ①，M-05 manifest sha 对账）；
    ③ 模型行 ⟹ 发射整数行（G5 `emitRow_valid` 的 ℝ 版）；
    ④ 12 阈（bound G < 12D + 主行 Σ ln ≥ 12 同在某点 ⟹ 矛盾）。
  * `LpGeoCore` ← formal_lp 几何移植（lp_ineqs_proofs 3,162 行 +
    lp_ineqs_proofs2 1,396 行 + lp_main_estimate 2,179 行的对应物；
    消费 `LpIneqs` 与 `lp_main_estimate` 两个冻结假设）。
  * 已知边界（不掩盖）：`ModelSat` 当前覆盖 G5 `Fam` 的 79 族；
    全库证书用到 216 族（lp-semantic-bridge-full-w1 普查，其
    `LpSemFamX` 146 族语义层在快照待落库）。族实例集规则已按
    G5 样例 recipe（LPRecipeG5Sample00.lean:87-115）逐项对账；
    与 HOL `lp_cond` 的逐族对账是 `LpGeoCore` 移植波的验收项。
-/

module

public import Kepler.LP.LPRecipeG5Bridge
public import Kepler.LP.LPSchema
public import Kepler.Text.Capstone
public import Kepler.Text.Local.LpMainEstimate
public import Kepler.Graphs.GoodList.GoodListDefs

@[expose] public section

set_option maxHeartbeats 1000000

namespace Kepler.Text.LP.Cover

open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Graphs

/-! ## §1 Real Semantic Layer -/

/-- LP 变量的实数赋值（几何点；HOL 侧 = lp_cond 的 g,h 诱导赋值，
lp_ineqs_proofs-compiled.hl:14-22）。 -/
abbrev LpPoint := LpVar → ℝ

/-- 非负赋值（Farkas/弱对偶论证的原始可行性半边）。 -/
def Nonneg (P : LpPoint) : Prop := ∀ v, 0 ≤ P v

/-- 实数列表左结合和（与 G5 `lsum` 同构，ℝ 版）。 -/
def lsumR : List ℝ → ℝ
  | [] => 0
  | x :: t => x + lsumR t

/-- 模型行在实点处的满足（`Σ aᵢ·Pᵢ ≤ b`，系数与右端为精确有理模型常量）。 -/
def mSatR (P : LpPoint) (m : ModelRow) : Prop :=
  lsumR (m.lc.map (fun t => (t.2 : ℝ) * P t.1)) ≤ (m.rhs : ℝ)

/-! ## §2 Model Instance Set and Full Model Satisfaction -/

/-- 节点族实例集（`list_of_elements` 序；HOL `list_of_elements` 的
keep-last 语义已在 G5 W1 层钉死）。 -/
def nodeIdx (g : GraphData) : List Nat := List.range g.elements.length

/-- 面族实例集。 -/
def faceIdx (g : GraphData) : List Nat := List.range g.faces.length

/-- k 边面族实例集（tau_sumk/sol_sumk 只挂在 k 边面上）。 -/
def faceKIdx (g : GraphData) (k : Nat) : List Nat :=
  (List.range g.faces.length).filter (fun i => (g.faces.getD i []).length == k)

/-- dart 族实例集。 -/
def dartIdx (g : GraphData) : List Nat := List.range g.darts.length

/-- k 边面 dart 族实例集（ineq107–115 挂 3-dart，ineq119/120/tau4 挂
4-dart，tau5 挂 5-dart）。 -/
def dartKIdx (g : GraphData) (k : Nat) : List Nat := List.range (g.dartsK k).length

/-- 族 → 合法实例下标集（GLPK 模型生成规则；与 G5 样例 recipe 逐项对账，
见模块头注记）。 -/
def famIndices (g : GraphData) : Fam → List Nat
  | .azim_sum | .azim_sum_neg | .rhazim_sum | .rhazim_sum_neg
  | .rho_def | .ln_def | .ln_def_neg | .ln_hi | .ln_lo
  | .rho_hi | .rho_lo | .yn_lo | .yn_hi => nodeIdx g
  | .tau_sum3 | .tau_sum3_neg | .sol_sum3 | .sol_sum3_neg => faceKIdx g 3
  | .tau_sum4 | .tau_sum4_neg | .sol_sum4 | .sol_sum4_neg => faceKIdx g 4
  | .tau_sum5 | .tau_sum5_neg | .sol_sum5 | .sol_sum5_neg => faceKIdx g 5
  | .tau_sum6 | .tau_sum6_neg | .sol_sum6 | .sol_sum6_neg => faceKIdx g 6
  | .tau_hi | .tau_lo => faceIdx g
  | .tau4 | .ineq119 | .ineq120 => dartKIdx g 4
  | .tau5 => dartKIdx g 5
  | .ineq107 | .ineq108 | .ineq109 | .ineq110 | .ineq111 | .ineq112
  | .ineq113 | .ineq114 | .ineq115 => dartKIdx g 3
  | _ => dartIdx g

/-- **全模型行满足**：模型的每个族在每个合法实例处的模型行都成立
（HOL `lp_cond` 语境下逐族引理库的合并读法；上集性质——逐终端证书
的行集是模型行集的子集，故全模型满足蕴含任一终端 LP 的行满足）。 -/
def ModelSat (g : GraphData) (P : LpPoint) : Prop :=
  ∀ f : Fam, ∀ i ∈ famIndices g f, mSatR P (modelOf g f i)

/-- 主行左端：Σ ln（HOL `list_sum (list_of_elements L) (ln_list h)`）。 -/
def LnSum (g : GraphData) (P : LpPoint) : ℝ :=
  lsumR (g.elements.map (fun x => P (.ln x)))

/-- **主行**：`12 ≤ Σ ln`（HOL `lnsum_ineq`，contravening 的
`scriptL V > 12` 经 BIJ h 的折算；每个终端 LP 由生成器追加该行）。 -/
def MainSat (g : GraphData) (P : LpPoint) : Prop := 12 ≤ LnSum g P

/-! ## §3 Terminal Tree Walk -/

/-- **树证书谓词**：证书树在每个 split 节点有子支覆盖、在每个终端叶
有反驳。`bc n i` = 节点 n 第 i 子的分支条件（HOL split 引理的析取支
语义），`cg n i g` = 该子的子图（HOL `split_list_hyp` 延拓；tri/edge/
218/236/mid/high/add_big 七型为恒等，quad/pent/hex 延拓面表）。
两者是参数而非本层定义——桥定理对任意取值成立；供给方按 HOL 规格
实例化后，覆盖义务与终端反驳义务都是不可伪造的真实数学义务。 -/
inductive TreeOK (bc : LpSplitNode → Nat → LpPoint → Prop)
    (cg : LpSplitNode → Nat → GraphData → GraphData) :
    GraphData → (LpPoint → Prop) → LpCaseTree → Prop where
  /-- 终端叶：当前图模型行 + 路径条件 ⟹ 矛盾。 -/
  | terminal {g acc term} :
      (∀ P, Nonneg P → ModelSat g P → acc P → False) →
      TreeOK bc cg g acc (.terminal term)
  /-- split 节点：①在路径条件之下必有一子，其分支条件与该子图的模型行
  同时成立（HOL：split 引理析取 + lp_cond_trans 的子图 lp_cond 输运）；
  ②每个子树在加强的路径条件下递归成立。 -/
  | split {g acc n cs} :
      (∀ P, Nonneg P → ModelSat g P → acc P →
        ∃ i, ∃ _h : i < cs.length,
          bc n i P ∧ ModelSat (cg n i g) P) →
      (∀ (i : Nat) (h : i < cs.length),
        TreeOK bc cg (cg n i g)
          (fun P => acc P ∧ bc n i P ∧ ModelSat (cg n i g) P)
          (cs.get ⟨i, h⟩)) →
      TreeOK bc cg g acc (.split n cs)

/-- **树行走定理**：树证书 ⟹ 根处「模型行 + 路径条件」不可同时满足。
对 `TreeOK` 推导作归纳；split 步用覆盖取子支，把分支条件与子图模型行
并入路径条件后应用归纳假设。 -/
theorem treeWalk (bc cg) {g acc t} (h : TreeOK bc cg g acc t) :
    ∀ P, Nonneg P → ModelSat g P → acc P → False := by
  induction h with
  | terminal hleaf => exact hleaf
  | split hcover _ ih =>
      intro P hP hM hA
      obtain ⟨i, hi, hb, hMc⟩ := hcover P hP hM hA
      exact ih i hi P hP hMc ⟨hA, hb, hMc⟩

/-- 单终端供给目标形（M-05 记录证书的桥接口谓词；`TreeOK` 的叶义务）。 -/
def TerminalRefuted (g : GraphData) (acc : LpPoint → Prop) : Prop :=
  ∀ P, Nonneg P → ModelSat g P → acc P → False

/-- 叶构造器别名（供给方按记录逐叶闭合时的入口）。 -/
theorem TreeOK.terminalRefuted {bc cg g acc term}
    (h : TerminalRefuted g acc) : TreeOK bc cg g acc (.terminal term) :=
  TreeOK.terminal h

/-! ## §4 Per-Graph Certificate Semantics and Root-Form Assembly -/

/-- **逐图 LP 证书语义**：不存在同时满足全模型行与主行的非负实点。
这是 W6Data 一张证书树（经 TreeOK 行走）最终供给的命题形，
也是几何核结论的消费形。 -/
def LpGraphCertified (g : GraphData) : Prop :=
  ∀ P : LpPoint, Nonneg P → ModelSat g P → MainSat g P → False

/-- 根形装配：根路径条件取主行的树证书 ⟹ 逐图证书语义。 -/
theorem lpGraphCertified_of_treeOK (bc cg) (g t)
    (h : TreeOK bc cg g (fun P => MainSat g P) t) : LpGraphCertified g :=
  fun P hP hM hMn => treeWalk bc cg h P hP hM hMn

/-! ## §5 Toy Demo (Two-Level Tree Verifying `TreeOK`/`treeWalk`, Not a Real Graph) -/

section Demo

def demoGraph : GraphData := { faces := [] }

def demoTC : LpTerminalCase := ⟨.p3, false, [], [], []⟩

def demoTree : LpCaseTree :=
  .split ⟨.edge, []⟩ [.terminal demoTC, .terminal demoTC]

def demoBc : LpSplitNode → Nat → LpPoint → Prop := fun _ i _ => i = 0 ∨ i = 1

/-- 玩具树证书：覆盖取第 0 子（bc 是恒真析取），叶由 Nonneg 与
根条件 `P dummy < 0` 矛盾闭合。 -/
theorem demoTreeOK :
    TreeOK demoBc (fun _ _ g => g) demoGraph (fun P => P .dummy < 0) demoTree := by
  refine TreeOK.split ?_ ?_
  · intro P _ hM _
    exact ⟨0, by decide, Or.inl rfl, hM⟩
  · intro i hi
    have hget : ([LpCaseTree.terminal demoTC, LpCaseTree.terminal demoTC].get
        ⟨i, hi⟩) = .terminal demoTC := by
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
    rw [hget]
    refine TreeOK.terminal ?_
    intro P hP _ hacc
    exact absurd hacc.1 (not_lt.mpr (hP .dummy))

/-- 玩具根形：treeWalk 端到端走通。 -/
theorem demo_certified :
    ∀ P, Nonneg P → ModelSat demoGraph P → P .dummy < 0 → False :=
  treeWalk demoBc (fun _ _ g => g) demoTreeOK

end Demo

/-! ## §6 Frozen Statement Bridge -/

/-- **几何核**（供给前提 ①；HOL 移植目标 =
`Lp_ineqs_proofs.contravening_lp_cond_alt`（lp_ineqs_proofs-compiled.hl:
407-416：good_list + Euler 计数 + iso ⟹ ∃ g h, lp_cond）+
`lnsum_ineq`（:427-431：主行）+ 逐族不等式引理库（lp_ineqs_proofs/
lp_ineqs_proofs2/lp_main_estimate 三件的对应物）在 Lean 侧的合并形。
消费冻结假设 `LpIneqs`（127 条 LP 非线性界）与 `lp_main_estimate`
（JEJTVGB）。结论中的图数据取 archive 条目 L 的面表（fgraph ℕ 定义性
= List (List ℕ)），与 HOL `hypermap_of_list L` 的模型行同源。 -/
def LpGeoCore : Prop :=
  Kepler.Assembly.LpIneqs → lp_main_estimate →
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      Kepler.Assembly.Contravening V →
      ∃ P : LpPoint, Nonneg P ∧ ModelSat ⟨L⟩ P ∧ MainSat ⟨L⟩ P

/-- **逐图证书总库**（供给前提 ②；HOL `Verify_all.verify_all` 的
Lean 桥接口形）：每张 archive 图都有一棵证书树，其树证书义务
（逐节点覆盖 + 逐终端反驳）全部成立，根路径条件 = 主行。
供给 = M-05 逐记录钉定证书（W6Data 树 + LPSchema 钉定 + §6 头注
的 ①–④ 引理链）。 -/
def LpArchiveCertified : Prop :=
  ∀ L ∈ Kepler.Assembly.tameArchiveLists,
    ∃ (t : LpCaseTree) (bc : LpSplitNode → Nat → LpPoint → Prop)
      (cg : LpSplitNode → Nat → GraphData → GraphData),
      TreeOK bc cg ⟨L⟩ (fun P => MainSat ⟨L⟩ P) t

/-- **LpCoverBridge 主定理**：几何核 + 逐图证书总库 ⟹ 冻结债务语句
（逐字形；`lpArchiveCertificatesDebt` 的替换证明项 =
`lpCoverBridge geoSupply certSupply`，供给落地后一行接线）。 -/
theorem lpCoverBridge (hgeo : LpGeoCore) (hcert : LpArchiveCertified)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V := by
  intro V hfan L hL hiso hC
  obtain ⟨P, hP0, hMs, hMn⟩ := hgeo hlpineq hmain V hfan L hL hiso hC
  obtain ⟨t, bc, cg, htree⟩ := hcert L hL
  exact treeWalk bc cg htree P hP0 hMs hMn

/-- 接线形（冻结签名逐字，`Assembly.lean:222-226` 的 hlpineq/hmain
前提序）：供给落地后 `lpArchiveCertificatesDebt` 的证明体 =
`lpArchiveCertificates_of_cover geo cert`。 -/
theorem lpArchiveCertificates_of_cover (hgeo : LpGeoCore)
    (hcert : LpArchiveCertified) (hlpineq : Kepler.Assembly.LpIneqs)
    (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V :=
  lpCoverBridge hgeo hcert hlpineq hmain

end Kepler.Text.LP.Cover
