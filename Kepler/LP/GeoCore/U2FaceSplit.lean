/-
  LpU2Asm — U2 per-graph `TreeOKX` assembly layer (lane
  `lp-u2-treex-assembly-w1`, 2026-12-08).

  ## What this module is

  `LpArchiveCertifiedX` (`LpBridgeFix.lean:130-134`) asks, for every graph,
  an existential `TreeOKX bc cg ⟨L⟩ (fun P => MainSatX ⟨L⟩ P) t`.  WO-2
  delivered the per-record packed data layer (42,889 `packedC/B/M = LlC/B/M`
  byte equalities in 672 batch modules); this lane delivers the per-graph
  tree-shaped assembly over 19,715 tame graphs (42,889 terminal records):

  * `cgU2` — the concrete child-graph function: the Lean mirror of
    `pipeline/lp/gen_farkas.py :: terminal_records` (the HOL split dispatch,
    prove_flyspeck_lp.hl:880-902): the seven identity split types keep the
    graph, quad children are `[s13, s24, s13, s24, root]`, pent children are
    `[root] ++ singles ++ twos` (11), hex children are `[root] ++ singles`
    (7), where the child graphs split the face table at the HOL
    `split_list` dart positions (`u2splitFacesAt`, mirror of
    `gen_farkas.split_list` / informal_computations.hl).
  * The per-graph batch modules (`Kepler.LP.U2Asm.B####`; data, delivered in
    the lane artifact, not in git) contain, per hid: the root face table
    (`parse_record` of the `.dat` hypermap string), the landed W6Data tree
    literal, the terminal-count tie to the M-05 manifest
    (`u2cnt_<hid> := rfl`), and the assembly theorem `u2asm_<hid>` with
    explicit supply slots — one `TerminalRefutedX` per terminal leaf (the
    WO-2 packed-route closure target, see `TermBound.sound_packed`) and one
    coverage obligation per split node (the HOL split-lemma port target) —
    plus the structural `TreeOKX` proof (constructor plumbing, mirroring the
    landed `LPCoverBridge.lean` §5 demo pattern).

  ## Trust boundaries

  * No `axiom` / `sorry` / `admit` / `native_decide`; purely additive; the
    landed bridge faces (`LpBridgeFix`, `LPCoverBridge`, `LpFamIdx`) are
    consumed unchanged.
  * `cgU2` is a definition, not a claim: the fleet slot statements are
    stated over `cgU2` path terms, so every `u2asm_<hid>` holds for ANY
    definition of `cgU2`.  The alignment of `cgU2` to the `.dat` recipe is
    not assumed — it is forced at the probe face by `rfl` checks against
    the generator-side leaf graphs (the same face-splitting code that the
    WO-2 SELFCHECK verified 42,889/42,889 rows bit-equal against the
    landed pin decodes).
  * The remaining closure obligations after this lane are named in the
    lane report: the L-to-hid identity bridge over `tameArchiveLists`, the
    split coverage lemmas (HOL 十型 port), and the per-record slot facts
    (`hasm`/`hcols`/`hln`/insts-legal).
-/
module

public import Kepler.LP.TreeCoverBridge

@[expose] public section

set_option maxHeartbeats 1000000

namespace Kepler.Text.LP.G5

open Kepler.Text.LP

/-! ## §1 The `split_list` face-table split (mirror of `gen_farkas.split_list`) -/

/-- `rotate_l(xs, i) = xs[i:] + xs[:i]` (Python 镜像; `i` 越界时与 Python 一致
取模效果由 `drop`/`take` 的饱和语义给出). -/
def u2rotL {α : Type} (xs : List α) (i : Nat) : List α := xs.drop i ++ xs.take i

/-- `split_list` 的 Lean 镜像：第一个 dart cycle 含 `dart` 的面被替换——
rotateL 到 dart 后再 rotateR 1（dart 对落到 (1,2) 位），长度 ≤ 3 保形，
否则切为 `rf.take 3` 与 `rf.head :: rf.drop 2` 两面；其余面原序保留。
`dart` 不在任何面中时返回原面表（Python 侧为异常；本定义取全函数从而
`cgU2` 处处可计算——SELFCHECK 保证真实 split 不触该臂）。 -/
def u2splitFacesAt : List (List Nat) → Nat × Nat → List (List Nat)
  | [], _ => []
  | f :: rest, d =>
      let prs := f.zip (GraphData.rot1 f)
      if d ∈ prs then
        let rf0 := u2rotL f (prs.idxOf d)
        let rf := rf0.getLastD 0 :: rf0.dropLast
        if rf.length ≤ 3 then rf :: rest
        else rf.take 3 :: (rf.headD 0 :: rf.drop 2) :: rest
      else f :: u2splitFacesAt rest d

/-- `split_list(hyp_list, dart)` 的 `GraphData` 级形式。 -/
def u2splitAt (g : GraphData) (dart : Nat × Nat) : GraphData :=
  { faces := u2splitFacesAt g.faces dart }

/-! ## §2 The split-children dispatch (mirror of `terminal_records`) -/

/-- pent/hex 子图的 dart 表：`rotate_l(list_pairs(sface), 1)`，逐对映射到
`Nat`（`.dat` split 面坐标非负；负值仅在越界回退臂出现，不参与真实
dispatch——生成器 SELFCHECK 逐节点核对）。 -/
def u2splitDarts (sf : List Int) : List (Nat × Nat) :=
  (u2rotL (sf.zip (u2rotL sf 1)) 1).map
    (fun p => (p.1.natAbs, p.2.natAbs))

/-- quad 子图函数：`[s13, s24, s13, s24, g]`（`terminal_records` 逐字）。
越界回退 `g`（真实树 quad 恰 5 子）。 -/
def u2quadKids (sf : List Int) (g : GraphData) : Nat → GraphData :=
  let s13 := u2splitAt g ((sf.getD 1 0).natAbs, (sf.getD 2 0).natAbs)
  let s24 := u2splitAt g ((sf.getD 0 0).natAbs, (sf.getD 1 0).natAbs)
  fun i =>
    match i with
    | 0 => s13
    | 1 => s24
    | 2 => s13
    | 3 => s24
    | _ => g

/-- pent 子图函数：`[g] ++ singles ++ twos`（11 子）；`twos[i]` 在
`singles[i]` 上按 `d2[i] = darts[(i+2) % 5]` 再切一刀。 -/
def u2pentKids (sf : List Int) (g : GraphData) : Nat → GraphData :=
  let darts := u2splitDarts sf
  let singles := darts.map (fun d => u2splitAt g d)
  let d2 := u2rotL darts 2
  let twos := (d2.zip singles).map (fun p => u2splitAt p.2 p.1)
  fun i =>
    match i with
    | 0 => g
    | i + 1 => if i < 5 then singles.getD i g else twos.getD (i - 5) g

/-- hex 子图函数：`[g] ++ singles`（7 子）。 -/
def u2hexKids (sf : List Int) (g : GraphData) : Nat → GraphData :=
  let darts := u2splitDarts sf
  let singles := darts.map (fun d => u2splitAt g d)
  fun i =>
    match i with
    | 0 => g
    | i + 1 => singles.getD i g

/-- **U2 子图函数**（`terminal_records` 的 Lean 镜像；HOL
`split_list_hyp` 延拓）：七型（tri/edge/s218/s236/mid/high/addBig）恒等，
quad/pent/hex 按子序 dispatch。 -/
def cgU2 (n : LpSplitNode) (i : Nat) (g : GraphData) : GraphData :=
  match n.splitType, n.splitFace with
  | .quad, sf => u2quadKids sf g i
  | .pent, sf => u2pentKids sf g i
  | .hex, sf => u2hexKids sf g i
  | _, _ => g

/-! ## §3 Toy Sanity Check (All `rfl`; Not a Real Graph, Only Verifies Computability of §1/§2 Definitions) -/

section ToyChecks

/-- 五环面在 dart (1,2) 处切开：rotateL 0 后 rotateR 1 给
`[5,1,2,3,4]`，长 5 > 3 ⇒ `[5,1,2]` 与 `[5,2,3,4]`（`[rf[0]] + rf[2:]`）。 -/
def toyFaces : List (List Nat) := [[1, 2, 3, 4, 5], [5, 4, 3]]

theorem toySplit13 : u2splitFacesAt toyFaces (1, 2)
    = [[5, 1, 2], [5, 2, 3, 4], [5, 4, 3]] := rfl

theorem toySplitMiss : u2splitFacesAt toyFaces (1, 5) = toyFaces := rfl

/-- quad dispatch：子 0/2 = s13，子 1/3 = s24，子 4 = 原。 -/
def toyQuad : LpSplitNode := ⟨.quad, [0, 1, 2, 3]⟩
def toyG : GraphData := { faces := [[0, 1, 2, 3], [3, 2, 4]] }

theorem toyQuadKid0 : cgU2 toyQuad 0 toyG = u2splitAt toyG (1, 2) := rfl
theorem toyQuadKid4 : cgU2 toyQuad 4 toyG = toyG := rfl

/-- 恒等型（tri）：子图 = 原图。 -/
theorem toyTriKid : cgU2 ⟨.tri, [0, 1, 2]⟩ 0 toyG = toyG := rfl

end ToyChecks

/-! ## §4 Axiom probes -/


end Kepler.Text.LP.G5
