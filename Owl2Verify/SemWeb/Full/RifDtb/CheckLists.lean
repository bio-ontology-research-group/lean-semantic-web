import Owl2Verify.SemWeb.Full.RifDtb.Validation

/-!
  Owl2Verify.SemWeb.Full.RifDtb.CheckLists
  Executable checks of the list built-ins (Sec. 4.11): the examples of the document and of the XPath functions the
  built-ins are adapted from, and structural theorems.
-/
set_option maxRecDepth 100000

namespace Owl2Verify.SemWeb.Full.RifDtb
namespace Validation

/-! ## 4.11 RIF lists: every example of the document -/

def li (l : List Int) : Obj := ol (l.map oi)
example : okP "is-list" [li [0, 1, 2, 3]] true = true := by decide +kernel
example : okP "is-list" [oi 1] false = true := by decide +kernel
example : okP "is-list" [ol [oi 0, oi 1, oi 2, li [3, 4]]] true = true := by decide +kernel
/-- open lists: `List(0 1 2 | List(3 4))` is the list `List(0 1 2 3 4)`; `List(1 | 2)` is an open list -/
example : (Obj.itail [oi 0, oi 1, oi 2] (li [3, 4]) == li [0, 1, 2, 3, 4]) = true := by decide +kernel
example : okP "is-list" [Obj.itail [oi 0, oi 1, oi 2] (li [3, 4])] true = true := by decide +kernel
example : okP "is-list" [Obj.itail [oi 1] (oi 2)] true = true := by decide +kernel
example : okP "list-contains" [li [0, 1, 2, 3, 4], oi 2] true = true := by decide +kernel
example : okP "list-contains" [li [0, 1, 2, 3, 4, 5, 2, 2], oi 2] true = true := by decide +kernel
example : okP "list-contains" [li [2, 2, 3, 4, 5, 2, 2], oi 1] false = true := by decide +kernel
example : okP "list-contains" [li [], oi 1] false = true := by decide +kernel
example : okP "list-contains" [ol [oi 0, oi 1, oi 2, oi 3, li [7, 8]], li [7, 8]] true = true := by decide +kernel
example : okP "list-contains" [ol [oi 0, oi 1, oi 2, oi 3, li [7, 8]], li [7, 7]] false = true := by decide +kernel
example : unspecP "list-contains" [oi 1, oi 1] = true := by decide +kernel
example : okF "make-list" [oi 0, oi 1, oi 2] (li [0, 1, 2]) = true := by decide +kernel
example : okF "make-list" [] (li []) = true := by decide +kernel
example : okF "make-list" [oi 0] (li [0]) = true := by decide +kernel
example : okF "make-list" [oi 0, oi 1, li [20, 21]] (ol [oi 0, oi 1, li [20, 21]]) = true := by decide +kernel
example : okF "make-list" [li [0, 1]] (ol [li [0, 1]]) = true := by decide +kernel
example : okF "count" [li [0, 1, 2, 3, 4]] (oi 5) = true := by decide +kernel
example : okF "count" [li [0]] (oi 1) = true := by decide +kernel
example : okF "count" [li [0, 0, 0]] (oi 3) = true := by decide +kernel
example : okF "count" [li []] (oi 0) = true := by decide +kernel
example : unspecF "count" [oi 3] = true := by decide +kernel
example : okF "get" [li [0, 1, 2, 3, 4], oi 0] (oi 0) = true := by decide +kernel
example : okF "get" [li [0, 1, 2, 3, 4], oi 1] (oi 1) = true := by decide +kernel
example : okF "get" [li [0, 1, 2, 3, 4], oi 4] (oi 4) = true := by decide +kernel
example : okF "get" [li [0, 1, 2, 3, 4], oi (-1)] (oi 4) = true := by decide +kernel
example : okF "get" [li [0, 1, 2, 3, 4], oi (-5)] (oi 0) = true := by decide +kernel
example : unspecF "get" [li [0, 1, 2, 3, 4], oi (-10)] = true := by decide +kernel
example : unspecF "get" [li [0, 1, 2, 3, 4], oi 5] = true := by decide +kernel
example : okF "sublist" [li [0, 1, 2, 3, 4], oi 0, oi 0] (li []) = true := by decide +kernel
example : okF "sublist" [li [0, 1, 2, 3, 4], oi 0, oi 1] (li [0]) = true := by decide +kernel
example : okF "sublist" [li [0, 1, 2, 3, 4], oi 0, oi 4] (li [0, 1, 2, 3]) = true := by decide +kernel
example : okF "sublist" [li [0, 1, 2, 3, 4], oi 0, oi 5] (li [0, 1, 2, 3, 4]) = true := by decide +kernel
example : okF "sublist" [li [0, 1, 2, 3, 4], oi 0, oi 10] (li [0, 1, 2, 3, 4]) = true := by decide +kernel
example : okF "sublist" [li [0, 1, 2, 3, 4], oi 0, oi (-2)] (li [0, 1, 2]) = true := by decide +kernel
example : okF "sublist" [li [0, 1, 2, 3, 4], oi 2, oi 4] (li [2, 3]) = true := by decide +kernel
example : okF "sublist" [li [0, 1, 2, 3, 4], oi 2, oi (-2)] (li [2]) = true := by decide +kernel
example : okF "sublist" [li [0, 1, 2, 3, 4], oi 0] (li [0, 1, 2, 3, 4]) = true := by decide +kernel
example : okF "sublist" [li [0, 1, 2, 3, 4], oi 3] (li [3, 4]) = true := by decide +kernel
example : okF "sublist" [li [0, 1, 2, 3, 4], oi (-2)] (li [3, 4]) = true := by decide +kernel
example : okF "append" [li [0, 1, 2], oi 3] (li [0, 1, 2, 3]) = true := by decide +kernel
example : okF "append" [li [0, 1, 2], oi 3, oi 4] (li [0, 1, 2, 3, 4]) = true := by decide +kernel
example : okF "append" [li [1, 1], li [1], li [1], ol [li [1]]]
    (ol [oi 1, oi 1, li [1], li [1], ol [li [1]]]) = true := by decide +kernel
example : okF "append" [li [], oi 1] (li [1]) = true := by decide +kernel
example : okF "concatenate" [li [0, 1, 2], li [3, 4, 5]] (li [0, 1, 2, 3, 4, 5]) = true := by decide +kernel
example : okF "concatenate" [li [1, 1], li [1], li [1]] (li [1, 1, 1, 1]) = true := by decide +kernel
example : okF "concatenate" [li []] (li []) = true := by decide +kernel
example : okF "concatenate" [li [], li [1], li [], li [2]] (li [1, 2]) = true := by decide +kernel
example : okF "insert-before" [li [0, 1, 2, 3, 4], oi 0, oi 99] (li [99, 0, 1, 2, 3, 4]) = true := by decide +kernel
example : okF "insert-before" [li [0, 1, 2, 3, 4], oi 1, oi 99] (li [0, 99, 1, 2, 3, 4]) = true := by decide +kernel
example : unspecF "insert-before" [li [0, 1, 2, 3, 4], oi 5, oi 99] = true := by decide +kernel
example : okF "insert-before" [li [0, 1, 2, 3, 4], oi (-1), oi 99] (li [0, 1, 2, 3, 99, 4]) = true := by decide +kernel
example : okF "insert-before" [li [0, 1, 2, 3, 4], oi (-5), oi 99] (li [99, 0, 1, 2, 3, 4]) = true := by decide +kernel
example : unspecF "insert-before" [li [0, 1, 2, 3, 4], oi (-10), oi 99] = true := by decide +kernel
example : okF "remove" [li [0, 1, 2, 3, 4], oi 0] (li [1, 2, 3, 4]) = true := by decide +kernel
example : okF "remove" [li [0, 1, 2, 3, 4], oi 1] (li [0, 2, 3, 4]) = true := by decide +kernel
example : okF "remove" [li [0, 1, 2, 3, 4], oi 4] (li [0, 1, 2, 3]) = true := by decide +kernel
example : unspecF "remove" [li [0, 1, 2, 3, 4], oi 5] = true := by decide +kernel
example : unspecF "remove" [li [0, 1, 2, 3, 4], oi 6] = true := by decide +kernel
example : okF "remove" [li [0, 1, 2, 3, 4], oi (-1)] (li [0, 1, 2, 3]) = true := by decide +kernel
example : okF "remove" [li [0, 1, 2, 3, 4], oi (-5)] (li [1, 2, 3, 4]) = true := by decide +kernel
example : unspecF "remove" [li [0, 1, 2, 3, 4], oi (-6)] = true := by decide +kernel
example : okF "reverse" [li [0, 1, 2, 3, 4]] (li [4, 3, 2, 1, 0]) = true := by decide +kernel
example : okF "reverse" [li [1]] (li [1]) = true := by decide +kernel
example : okF "reverse" [li []] (li []) = true := by decide +kernel
example : okF "index-of" [li [0, 1, 2, 3, 4], oi 2] (li [2]) = true := by decide +kernel
example : okF "index-of" [li [0, 1, 2, 3, 4, 5, 2, 2], oi 2] (li [2, 6, 7]) = true := by decide +kernel
example : okF "index-of" [li [2, 2, 3, 4, 5, 2, 2], oi 2] (li [0, 1, 5, 6]) = true := by decide +kernel
example : okF "index-of" [li [2, 2, 3, 4, 5, 2, 2], oi 1] (li []) = true := by decide +kernel
example : okF "union" [li [0, 1, 2, 4], li [3, 4, 5, 6]] (li [0, 1, 2, 4, 3, 5, 6]) = true := by decide +kernel
example : okF "union" [li [0, 1, 2, 3], li [4]] (li [0, 1, 2, 3, 4]) = true := by decide +kernel
example : okF "union" [li [0, 1, 2, 3], li [3]] (li [0, 1, 2, 3]) = true := by decide +kernel
example : okF "union" [li [0, 2, 1, 0]] (li [0, 2, 1]) = true := by decide +kernel
example : okF "distinct-values" [li [0, 1, 2, 3, 4]] (li [0, 1, 2, 3, 4]) = true := by decide +kernel
example : okF "distinct-values" [li [0, 1, 2, 3, 4, 0, 4]] (li [0, 1, 2, 3, 4]) = true := by decide +kernel
example : okF "distinct-values" [li [3, 3, 3]] (li [3]) = true := by decide +kernel
example : okF "intersect" [li [0, 1, 2, 3, 4], li [1, 3]] (li [1, 3]) = true := by decide +kernel
example : okF "intersect" [li [0, 1, 2, 3, 4], li [3, 1]] (li [1, 3]) = true := by decide +kernel
example : okF "intersect" [li [0, 1, 2, 3, 4], li []] (li []) = true := by decide +kernel
example : okF "intersect" [li [0, 1, 2, 3, 4], li [0, 1, 2, 3, 4, 5, 6]] (li [0, 1, 2, 3, 4]) = true := by decide +kernel
example : okF "except" [li [0, 1, 2, 3, 4], li [1, 3]] (li [0, 2, 4]) = true := by decide +kernel
example : okF "except" [li [0, 1, 2, 3, 4], li []] (li [0, 1, 2, 3, 4]) = true := by decide +kernel
example : okF "except" [li [0, 1, 2, 3, 4], li [0, 1, 2, 3, 4]] (li []) = true := by decide +kernel
/-- items are compared by identity of domain elements: `1` (integer) is not `"1"` or `1.0`
    (double), but is `1.0` (decimal) -/
example : okF "index-of" [ol [oi 1, os "1", lx .double "1", lx .decimal "1.0"], oi 1] (li [0, 3]) = true := by decide +kernel

/-- 4.11.4.11 Note: `func:union` is `func:distinct-values` of `func:concatenate`. -/
theorem union_eq_distinct_concat (P : Params) (args : List Obj) (hargs : args.mapM Obj.items? ≠ none) :
    (listFunc "union" (.atLeast 1) (fun _ args => do
      let ls ← args.mapM Obj.items?
      some (.lst (dedupObj ls.flatten)))).eval P args =
    ((listFunc "concatenate" (.atLeast 1) (fun _ args => do
      let ls ← args.mapM Obj.items?
      some (.lst ls.flatten))).eval P args).bind
      (fun r => (listFunc "distinct-values" (.exactly 1) (fun _ args => match args with
        | [l] => l.items?.map (fun xs => Obj.lst (dedupObj xs))
        | _ => none)).eval P [r]) := by
  simp only [listFunc]
  cases h : args.mapM Obj.items? with
  | none => exact absurd h hargs
  | some ls => simp [Obj.items?]

/-- `func:reverse` is an involution on lists. -/
theorem reverse_involutive (P : Params) (xs : List Obj) :
    ((callFunc P "reverse" [.lst xs]).bind (fun r => callFunc P "reverse" [r])) = some (.lst xs) := by
  have h : ∀ ys : List Obj, callFunc P "reverse" [.lst ys] = some (.lst ys.reverse) := by
    intro ys; rfl
  rw [h]; simp only [Option.bind_some]; rw [h]; simp

/-- `func:count` of `func:make-list` is the number of arguments. -/
theorem count_make_list (P : Params) (xs : List Obj) :
    ((callFunc P "make-list" xs).bind (fun l => callFunc P "count" [l])) = some (Obj.int xs.length) := by
  rfl

/-- Position numbering (Sec. 4.11.1): `-1` is the last position. -/
theorem normPos_neg_one (n : Nat) (h : 0 < n) : normPos n (-1) = some (n - 1) := by
  simp [normPos]
  omega


end Validation
end Owl2Verify.SemWeb.Full.RifDtb
