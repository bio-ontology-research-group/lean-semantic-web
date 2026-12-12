import Owl2Verify.SemWeb.Full.Did11.Relative
/-!
# DID v1.1, Section 4: Data Model

"A DID document consists of a map of entries, where each entry consists of a key/value pair
... All entry keys in the DID document data model are strings.  All entry values are expressed
using one of the data types in the table below".

`Value DT DB` has one constructor per row of the Section 4 table (map, list, set, datetime,
string, integer, double, boolean, null).  The `datetime` and `double` rows are defined by
XML Schema 1.1 Part 2, which this translation does not restate: their value spaces are the
type parameters `DT` and `DB` (parameter).  The INFRA constraints ("no key appearing twice",
"does not contain the same item twice") are `Value.wf`; "ordering of a map or set is not
important" is `Value.sameUpToOrder`.
-/

namespace Owl2Verify.SemWeb.Full.Did11

/-- Section 4 table: the nine data types of the DID document data model. -/
inductive Value (DT DB : Type) where
  /-- "A finite ordered sequence of key/value pairs, with no key appearing twice". -/
  | map : List (String × Value DT DB) → Value DT DB
  /-- "A finite ordered sequence of items". -/
  | list : List (Value DT DB) → Value DT DB
  /-- "A finite ordered sequence of items that does not contain the same item twice". -/
  | set : List (Value DT DB) → Value DT DB
  /-- "capable of losslessly expressing all values expressible by a dateTime" (XSD 1.1). -/
  | datetime : DT → Value DT DB
  /-- "A sequence of code units". -/
  | string : String → Value DT DB
  /-- "A real number without a fractional component". -/
  | integer : Int → Value DT DB
  /-- "A real number with a fractional component" (XSD double). -/
  | double : DB → Value DT DB
  /-- "A value that is either true or false". -/
  | boolean : Bool → Value DT DB
  /-- "A value that is used to indicate the lack of a value". -/
  | null : Value DT DB
  deriving Inhabited

variable {DT DB : Type}

mutual
/-- Structural equality (maps and sets compared as sequences, in INFRA order). -/
def Value.beq [BEq DT] [BEq DB] : Value DT DB → Value DT DB → Bool
  | .map a, .map b => Value.beqMap a b
  | .list a, .list b => Value.beqList a b
  | .set a, .set b => Value.beqList a b
  | .datetime a, .datetime b => a == b
  | .string a, .string b => a == b
  | .integer a, .integer b => a == b
  | .double a, .double b => a == b
  | .boolean a, .boolean b => a == b
  | .null, .null => true
  | _, _ => false
def Value.beqMap [BEq DT] [BEq DB] : List (String × Value DT DB) → List (String × Value DT DB) → Bool
  | [], [] => true
  | (k, v) :: a, (k', v') :: b => k == k' && Value.beq v v' && Value.beqMap a b
  | _, _ => false
def Value.beqList [BEq DT] [BEq DB] : List (Value DT DB) → List (Value DT DB) → Bool
  | [], [] => true
  | v :: a, v' :: b => Value.beq v v' && Value.beqList a b
  | _, _ => false
end

instance [BEq DT] [BEq DB] : BEq (Value DT DB) := ⟨Value.beq⟩

/-- No item occurs twice (with respect to `==`). -/
def noDupBy {α : Type} (eq : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => !(xs.any (eq x)) && noDupBy eq xs

mutual
/-- INFRA well-formedness: map keys are distinct, set items are distinct, recursively. -/
def Value.wf [BEq DT] [BEq DB] : Value DT DB → Bool
  | .map kvs => noDupBy (· == ·) (kvs.map (·.1)) && Value.wfMap kvs
  | .list vs => Value.wfList vs
  | .set vs => noDupBy Value.beq vs && Value.wfList vs
  | _ => true
def Value.wfMap [BEq DT] [BEq DB] : List (String × Value DT DB) → Bool
  | [] => true
  | (_, v) :: r => Value.wf v && Value.wfMap r
def Value.wfList [BEq DT] [BEq DB] : List (Value DT DB) → Bool
  | [] => true
  | v :: r => Value.wf v && Value.wfList r
end

mutual
/-- Nesting size (fuel bound for `sameUpToOrder`). -/
def Value.size : Value DT DB → Nat
  | .map kvs => Value.sizeMap kvs + 1
  | .list vs => Value.sizeList vs + 1
  | .set vs => Value.sizeList vs + 1
  | _ => 1
def Value.sizeMap : List (String × Value DT DB) → Nat
  | [] => 0
  | (_, v) :: r => Value.size v + Value.sizeMap r
def Value.sizeList : List (Value DT DB) → Nat
  | [] => 0
  | v :: r => Value.size v + Value.sizeList r
end

/-- Section 4: "unless otherwise stated, ordering of a map or set is not important".  Two
values are the same up to the order of map entries and set items (lists keep their order).
Modelling note: the recursion uses fuel; `Value.sameUO` supplies the size of the values. -/
def sameUpToOrder [BEq DT] [BEq DB] : Nat → Value DT DB → Value DT DB → Bool
  | 0, _, _ => false
  | n + 1, .map a, .map b =>
    a.length == b.length &&
    a.all (fun (k, v) => b.any (fun (k', v') => k == k' && sameUpToOrder n v v'))
  | n + 1, .set a, .set b =>
    a.length == b.length &&
    a.all (fun v => b.any (fun v' => sameUpToOrder n v v')) &&
    b.all (fun v' => a.any (fun v => sameUpToOrder n v v'))
  | n + 1, .list a, .list b =>
    a.length == b.length && (a.zip b).all (fun (v, v') => sameUpToOrder n v v')
  | _ + 1, v, v' => v.beq v'

def Value.sameUO [BEq DT] [BEq DB] (v w : Value DT DB) : Bool :=
  sameUpToOrder (v.size + w.size + 1) v w

/-- Look up an entry of a map value. -/
def Value.get? : Value DT DB → String → Option (Value DT DB)
  | .map kvs, k => (kvs.find? (·.1 == k)).map (·.2)
  | _, _ => none

/-- The string, if the value is a string. -/
def Value.str? : Value DT DB → Option String
  | .string s => some s
  | _ => none

/-- The items of a set or list. -/
def Value.items : Value DT DB → List (Value DT DB)
  | .set vs => vs
  | .list vs => vs
  | _ => []

/-- A concrete instance for examples: datetimes and doubles as their lexical strings. -/
abbrev V := Value String String

/-- Checks of the Section 4 constraints. -/
theorem map_dup_key_not_wf :
    (Value.map [("id", .string "a"), ("id", .string "b")] : V).wf = false ∧
    (Value.set [.string "x", .string "x"] : V).wf = false ∧
    (Value.list [.string "x", .string "x"] : V).wf = true := by decide

theorem set_order_irrelevant :
    (Value.set [.string "a", .string "b"] : V).sameUO (.set [.string "b", .string "a"]) = true ∧
    (Value.list [.string "a", .string "b"] : V).sameUO (.list [.string "b", .string "a"]) = false ∧
    (Value.map [("a", .null), ("b", .boolean true)] : V).sameUO
      (.map [("b", .boolean true), ("a", .null)]) = true := by decide

end Owl2Verify.SemWeb.Full.Did11
