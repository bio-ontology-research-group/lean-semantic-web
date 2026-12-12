import Owl2Verify.SemWeb.Full.XpathFunctions.Strings

/-!
# F&O 3.1 §7 (Boolean values) and the §14 sequence functions in scope

§7.1 fn:true / fn:false, §7.2 op:boolean-equal / less-than / greater-than, §7.3 fn:boolean
(effective boolean value) and fn:not; §14.1.5 fn:insert-before, §14.1.6 fn:remove, §14.1.7
fn:reverse, §14.1.8 fn:subsequence, §14.2.1 fn:distinct-values, §14.2.2 fn:index-of, §14.4.1
fn:count (the XPath functions behind the RIF-DTB list built-ins).

Sequences are `List Item`; nodes and function items (including maps and arrays) are opaque
identifiers. Atomization (§2.1) is not modelled: functions whose signature requires atomic values
take the atomized sequence.
-/

namespace Owl2Verify.SemWeb.Full.XpathFunctions

/-! ## §7.1 and §7.2 -/

/-- §7.1.1 fn:true "The result is equivalent to xs:boolean("1")". -/
def fnTrue : Bool := true
/-- §7.1.2 fn:false "The result is equivalent to xs:boolean("0")". -/
def fnFalse : Bool := false

/-- §7.1 examples: fn:true() returns xs:boolean(1), fn:false() returns xs:boolean(0). -/
theorem true_false_examples :
    lexBoolean "1".toList = some fnTrue ∧ lexBoolean "0".toList = some fnFalse := by decide

/-- §7.2.1 op:boolean-equal: "returns true if both arguments are true or if both arguments are
false". -/
def booleanEqual (a b : Bool) : Bool := a == b
/-- §7.2.2 op:boolean-less-than: "true if $arg1 is false and $arg2 is true". -/
def booleanLessThan (a b : Bool) : Bool := !a && b
/-- §7.2.3 op:boolean-greater-than: "the same result as op:boolean-less-than($B, $A)". -/
def booleanGreaterThan (a b : Bool) : Bool := booleanLessThan b a

/-- §7.2 truth tables. -/
theorem boolean_operator_table :
    booleanLessThan false true = true ∧ booleanLessThan true false = false ∧
    booleanLessThan true true = false ∧ booleanGreaterThan true false = true ∧
    booleanEqual false false = true ∧ booleanEqual true false = false := by decide

/-! ## §7.3 -/

/-- §7.3.1 fn:boolean: "If $arg is the empty sequence, fn:boolean returns false. If $arg is a
sequence whose first item is a node, fn:boolean returns true. If $arg is a singleton value of type
xs:boolean or a derived from xs:boolean, fn:boolean returns $arg. If $arg is a singleton value of
type xs:string or a type derived from xs:string, xs:anyURI or a type derived from xs:anyURI, or
xs:untypedAtomic, fn:boolean returns false if the operand value has zero length; otherwise it
returns true. If $arg is a singleton value of any numeric type or a type derived from a numeric
type, fn:boolean returns false if the operand value is NaN or is numerically equal to zero;
otherwise it returns true"; "In all cases other than those listed above, fn:boolean raises a type
error [err:FORG0006]." -/
def fnBoolean (s : List Item) : Res Bool :=
  match s with
  | [] => .ok false
  | .node _ :: _ => .ok true
  | [.atomic a] =>
    if a.type.derivesFrom .boolean then
      match a.val with | .bool b => .ok b | _ => .err .FORG0006
    else if a.type.isStringLike then
      match a.val with | .str s => .ok !s.isEmpty | _ => .err .FORG0006
    else if a.type.isNumeric then
      match a.toNum? with
      | some (.int i) => .ok (i ≠ 0)
      | some (.dec q) => .ok (q ≠ 0)
      | some (.flt x) | some (.dbl x) => .ok !(x.isNaN || x.isZero)
      | none => .err .FORG0006
    else .err .FORG0006
  | _ => .err .FORG0006

/-- §7.3.2 fn:not. -/
def fnNot (s : List Item) : Res Bool := (fnBoolean s).bind fun b => .ok !b

/-- A shorthand for a string item. -/
def si (s : String) : Item := .atomic (AV.ofString s)
/-- A shorthand for an integer item. -/
def ii (i : Int) : Item := .atomic (AV.ofInt i)

/-- §7.3.1 / §7.3.2 examples with $abc := ("a", "b", ""): fn:boolean($abc) raises FORG0006,
$abc[1] gives true, $abc[0] (the empty sequence) false, $abc[3] false, fn:boolean([]) raises
FORG0006 (an array is a function item); fn:not(fn:true()) = false, fn:not(()) = true,
fn:not("false") = false, fn:not(1 to 10) raises FORG0006; the Note fn:boolean("false") = true. -/
theorem boolean_examples :
    fnBoolean [si "a", si "b", si ""] = .err .FORG0006 ∧
    fnBoolean [si "a"] = .ok true ∧ fnBoolean [] = .ok false ∧ fnBoolean [si ""] = .ok false ∧
    fnBoolean [.fn 0] = .err .FORG0006 ∧
    fnNot [.atomic (AV.ofBool true)] = .ok false ∧ fnNot [] = .ok true ∧
    fnNot [si "false"] = .ok false ∧
    fnNot ((List.range 10).map fun (i : Nat) => ii ((i : Int) + 1)) = .err .FORG0006 ∧
    fnBoolean [si "false"] = .ok true ∧
    fnBoolean [.atomic (AV.ofDouble .nan)] = .ok false ∧
    fnBoolean [.atomic (AV.ofDec 0)] = .ok false ∧ fnBoolean [.node 3, ii 0] = .ok true := by
  decide +kernel

/-! ## §14.1 -/

/-- §14.1.5 fn:insert-before: "all items of $target whose index is less than $position, followed
by all items of $inserts, followed by the remaining elements of $target". -/
def insertBefore (target : List Item) (position : Int) (inserts : List Item) : List Item :=
  let n := ((position - 1).toNat)
  target.take n ++ inserts ++ target.drop n

/-- §14.1.6 fn:remove: "all items of $target whose index is less than $position, followed by all
items of $target whose index is greater than $position". -/
def fnRemove (target : List Item) (position : Int) : List Item :=
  (target.zip (List.range target.length)).filterMap fun (x, i) =>
    if ((i : Int) + 1) = position then none else some x

/-- §14.1.7 fn:reverse. -/
def fnReverse (s : List Item) : List Item := s.reverse

/-- §14.1.8 fn:subsequence: "$sourceSeq[fn:round($startingLoc) le position() and position() lt
fn:round($startingLoc) + fn:round($length)]" (doubles, with the comparison operators of §4.3). -/
def subsequence (P : NumParams) (src : List Item) (start : FVal) (length : Option FVal := none) :
    List Item :=
  let rs := fnRound P (.dbl start)
  let hi : Option NumV := length.map fun l =>
    match numericAdd P rs (fnRound P (.dbl l)) with | .ok v => v | .err _ => .dbl .nan
  (src.zip (List.range src.length)).filterMap fun (x, i) =>
    let pv : NumV := .int ((i : Int) + 1)
    let ge := numericLessThan P rs pv || numericEqual P rs pv
    let lt := match hi with | none => true | some h => numericLessThan P pv h
    if ge && lt then some x else none

/-- §14.4.1 fn:count. -/
def fnCount (s : List Item) : Nat := s.length

/-- The sequence ("a", "b", "c"). -/
def abc : List Item := [si "a", si "b", si "c"]

/-- §14.1.5–14.1.8 and §14.4.1 examples. -/
theorem sequence_examples :
    insertBefore abc 0 [si "z"] = [si "z", si "a", si "b", si "c"] ∧
    insertBefore abc 1 [si "z"] = [si "z", si "a", si "b", si "c"] ∧
    insertBefore abc 2 [si "z"] = [si "a", si "z", si "b", si "c"] ∧
    insertBefore abc 3 [si "z"] = [si "a", si "b", si "z", si "c"] ∧
    insertBefore abc 4 [si "z"] = [si "a", si "b", si "c", si "z"] ∧
    fnRemove abc 0 = abc ∧ fnRemove abc 1 = [si "b", si "c"] ∧ fnRemove abc 6 = abc ∧
    fnRemove [] 3 = [] ∧
    fnReverse abc = [si "c", si "b", si "a"] ∧ fnReverse [si "hello"] = [si "hello"] ∧
    fnReverse [] = [] ∧ fnReverse [.fn 1] = [.fn 1] ∧ fnReverse [.fn 1, .fn 2] = [.fn 2, .fn 1] ∧
    subsequence testNum ((List.range 5).map fun (i : Nat) => si s!"item{i + 1}") (.finite 4)
      = [si "item4", si "item5"] ∧
    subsequence testNum ((List.range 5).map fun (i : Nat) => si s!"item{i + 1}") (.finite 3)
      (some (.finite 2)) = [si "item3", si "item4"] ∧
    subsequence testNum abc .negInf (some .posInf) = [] ∧
    fnCount [.node 1, .node 2] = 2 ∧ fnCount [] = 0 ∧
    fnCount [.atomic (AV.ofDec (985/10)), .atomic (AV.ofDec (983/10)), .atomic (AV.ofDec (989/10))]
      = 3 ∧ fnCount [.fn 0] = 1 := by
  decide +kernel

/-! ## §14.2 value comparison of atomic values -/

/-- The kind of a date/time type. -/
def dtKindOf (t : XsType) : Option DTKind :=
  if t.derivesFrom .dateTime then some .dateTime else if t == .date then some .date
  else if t == .time then some .time else if t == .gYearMonth then some .gYearMonth
  else if t == .gYear then some .gYear else if t == .gMonthDay then some .gMonthDay
  else if t == .gDay then some .gDay else if t == .gMonth then some .gMonth else none

/-- The "eq" operator on two atomic values (XPath 3.1 §3.7.2 with the F&O operator mapping):
`none` when "the eq operator is not defined for their types". Values of type xs:untypedAtomic are
compared as strings (§14.2.1, §14.2.2), xs:anyURI promotes to xs:string; date/time values use the
implicit timezone `itz`. -/
def atomicEq (P : NumParams) (coll : Collation) (itz : Int) (a b : AV) : Option Bool :=
  if a.type.isNumeric ∧ b.type.isNumeric then
    match a.toNum?, b.toNum? with
    | some x, some y => some (numericEqual P x y)
    | _, _ => none
  else if a.type.isStringLike ∧ b.type.isStringLike then
    match a.val, b.val with
    | .str x, .str y => some (coll.compare x y == .eq)
    | _, _ => none
  else match a.val, b.val with
    | .bool x, .bool y => some (x == y)
    | .dur x, .dur y => some (durationEqual x y)
    | .dt x, .dt y =>
      match dtKindOf a.type, dtKindOf b.type with
      | some ka, some kb =>
        if ka ≠ kb then none else
        some (match ka with
          | .dateTime => dateTimeEqual itz x y
          | .date => dateEqual itz x y
          | .time => timeEqual itz x y
          | .gYearMonth => gYearMonthEqual itz x y
          | .gYear => gYearEqual itz x y
          | .gMonthDay => gMonthDayEqual itz x y
          | .gMonth => gMonthEqual itz x y
          | .gDay => gDayEqual itz x y)
      | _, _ => none
    | .bin x, .bin y =>
      if a.type.primitive = b.type.primitive then some (x == y) else none
    | .qname _ n1 l1, .qname _ n2 l2 => some (n1 == n2 && l1 == l2)
    | _, _ => none

/-- NaN test for the §14.2.1 rule "although NaN does not equal itself, if $arg contains multiple
NaN values a single NaN is returned" (deep-equal treats NaN as equal to NaN). -/
def isNaNAV (a : AV) : Bool := match a.val with | .fp .nan => true | _ => false

/-- §14.2.2 fn:index-of: "a sequence of positive integers giving the positions within the sequence
$seq of items that are equal to $search ... compared with $search under the rules for the eq
operator ... Values that cannot be compared ... are considered to be distinct". -/
def indexOf (P : NumParams) (ctx : StrCtx) (itz : Int) (seq : List AV) (search : AV)
    (collation : Option Str := none) : Res (List Nat) := do
  let c ← chooseCollation ctx collation
  pure ((seq.zip (List.range seq.length)).filterMap fun (x, i) =>
    if atomicEq P c itz x search = some true then some (i + 1) else none)

/-- §14.2.1 fn:distinct-values: "removing from $arg all but one of a set of values that are
considered equal to one another ... fn:deep-equal($J, $K, $coll)". The order and the choice of
representative are implementation-dependent; this instance keeps the first occurrence. -/
def distinctValues (P : NumParams) (ctx : StrCtx) (itz : Int) (s : List AV)
    (collation : Option Str := none) : Res (List AV) := do
  let c ← chooseCollation ctx collation
  let same (x y : AV) : Bool := atomicEq P c itz x y == some true || (isNaNAV x && isNaNAV y)
  pure (s.foldl (fun acc x => if acc.any (same x) then acc else acc ++ [x]) [])

/-- §14.2.1 permitted results: "(a) no two items in the result sequence compare equal to each
other, and (b) every input item that does not appear in the result sequence compares equal to some
item that does appear in the result sequence" (plus: every result item is an input item). -/
def distinctValuesOK (P : NumParams) (c : Collation) (itz : Int) (input out : List AV) : Bool :=
  let same (x y : AV) : Bool := atomicEq P c itz x y == some true || (isNaNAV x && isNaNAV y)
  out.all (input.contains ·) &&
    (out.zip (List.range out.length)).all (fun (x, i) =>
      (out.zip (List.range out.length)).all fun (y, j) => i == j || !same x y) &&
    input.all fun x => out.contains x || out.any (same x)

/-- §14.2.1 / §14.2.2 examples: distinct-values((1, 2.0, 3, 2)) is a permutation of (1, 3, 2.0)
("The result may include either the xs:integer 2 or the xs:decimal 2.0"); the untypedAtomic
example; index-of((10, 20, 30, 40), 35) = (); index-of((10, 20, 30, 30, 20, 10), 20) = (2, 5);
index-of(("a", "sport", "and", "a", "pastime"), "a") = (1, 4); index-of(current-date(), 23) = ();
index-of of the atomized array [1, [5, 6], [6, 7]] for 6 = (3, 4); the NMTOKENS example = 3. -/
theorem distinct_index_examples :
    let ua (s : String) : AV := ⟨.untypedAtomic, .str s.toList⟩
    let I := AV.ofInt
    distinctValues testNum codepointCtx 0 [I 1, AV.ofDec 2, I 3, I 2] = .ok [I 1, AV.ofDec 2, I 3] ∧
    distinctValuesOK testNum codepointCollation 0 [I 1, AV.ofDec 2, I 3, I 2] [I 1, I 3, AV.ofDec 2]
      = true ∧
    distinctValuesOK testNum codepointCollation 0 [I 1, AV.ofDec 2, I 3, I 2] [I 1, I 3, I 2]
      = true ∧
    distinctValues testNum codepointCtx 0 [ua "cherry", ua "plum", ua "plum"]
      = .ok [ua "cherry", ua "plum"] ∧
    distinctValues testNum codepointCtx 0 [AV.ofDouble .nan, AV.ofDouble .nan] = .ok [AV.ofDouble .nan] ∧
    indexOf testNum codepointCtx 0 [I 10, I 20, I 30, I 40] (I 35) = .ok [] ∧
    indexOf testNum codepointCtx 0 [I 10, I 20, I 30, I 30, I 20, I 10] (I 20) = .ok [2, 5] ∧
    indexOf testNum codepointCtx 0 (["a", "sport", "and", "a", "pastime"].map AV.ofString)
      (AV.ofString "a") = .ok [1, 4] ∧
    indexOf testNum codepointCtx 0 [⟨.date, .dt (dA "2026-12-11")⟩] (I 23) = .ok [] ∧
    indexOf testNum codepointCtx 0 [I 1, I 5, I 6, I 6, I 7] (I 6) = .ok [3, 4] ∧
    indexOf testNum codepointCtx 0 (["red", "green", "blue"].map fun s => ⟨.NMTOKEN, .str s.toList⟩)
      (AV.ofString "blue") = .ok [3] := by
  decide +kernel

/-- §14.2.1 "If xs:dateTime, xs:date or xs:time values do not have a timezone, they are considered
to have the implicit timezone ... xs:dateTime, xs:date or xs:time values can compare equal even if
their timezones are different"; "positive zero is equal to negative zero". -/
theorem distinct_values_notes :
    distinctValues testNum codepointCtx tzm5
      [⟨.dateTime, .dt (dT "2002-04-02T12:00:00")⟩, ⟨.dateTime, .dt (dT "2002-04-02T17:00:00Z")⟩]
      = .ok [⟨.dateTime, .dt (dT "2002-04-02T12:00:00")⟩] ∧
    distinctValues testNum codepointCtx 0 [AV.ofDouble (.zero false), AV.ofDouble (.zero true)]
      = .ok [AV.ofDouble (.zero false)] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.XpathFunctions
