/-
  Kepler/Graphs/GoodList/GoodListChain — 逐片链的**符号化**组合子（P6-C，Zero-Mathlib）。

  纯内核、零 Mathlib：提供 `all_drop_of_split`（保留原公开签名）与通用 `all_of_take_drop_fn`。
-/
module

@[expose] public section

namespace Kepler.Assembly

/-- 逐片链（符号版）：`l` 从 `m` 起的第一片 `n` 个元素全真，且 `l` 从
`m + n` 起的尾巴全真，则 `l` 从 `m` 起的整段全真。

纯内核：只用 `List.take_append_drop` / `List.drop_drop` / `List.all_append`。 -/
theorem all_drop_of_split {α : Type} {l : List α} {f : α → Bool} {m n : Nat}
    (h1 : ((l.drop m).take n).all f = true)
    (h2 : (l.drop (m + n)).all f = true) :
    (l.drop m).all f = true := by
  rw [← List.take_append_drop n (l.drop m), List.drop_drop, List.all_append, h1, h2]
  rfl

/-- 通用两片组合器：`l.take n` 与 `l.drop n` 各自满足 `f`，则整表 `l` 满足 `f`。 -/
theorem all_of_take_drop_fn {α : Type} {l : List α} {f : α → Bool} {n : Nat}
    (h1 : (l.take n).all f = true) (h2 : (l.drop n).all f = true) :
    l.all f = true := by
  rw [← List.take_append_drop n l, List.all_append, h1, h2]
  rfl

end Kepler.Assembly
