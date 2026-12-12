/-!
  Owl2Verify.SemWeb.Full.JsonLdFraming.Json

  Part 1 of the Lean translation of JSON-LD 1.1 Framing (W3C Recommendation 16 July 2020,
  https://www.w3.org/TR/json-ld11-framing/).  This part holds the shared data layer:

  * the JSON-LD internal representation (§1.4 "JSON-LD internal representation": arrays,
    maps, strings, numbers, booleans and null), maps as ordered entry lists;
  * map operations, lexicographic ordering, equivalence of values;
  * the keyword list: JSON-LD 1.1 keywords plus the framing keywords of §1.5;
  * the "add value" macro of JSON-LD 1.1 API §1.4.1 (used by "add ... to parent");
  * the error codes of §5.2 (JsonLdFramingErrorCode), and a carrier for the error codes of
    the JSON-LD 1.1 API raised by the algorithms framing delegates to.

  Modelling note: this module is self-contained on purpose (the JSON-LD expansion and
  RDF modules are edited concurrently).  The design follows
  `Owl2Verify.SemWeb.Full.JsonLdExpand.Json` (same representation of JSON values), but the
  declarations are local.  Core Lean 4 only.  No axioms, no partial definitions.
-/

namespace Owl2Verify.SemWeb.Full.JsonLdFraming

/-! ## Numbers -/

/-- §1.4 "number": "a number is equivalent to either a long or double".  Modelling note:
represented exactly as `mantissa × 10^exponent`; floating point is not modelled (framing
never computes with numbers, it only copies and compares them). -/
structure JNum where
  mantissa : Int
  exponent : Int
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A JSON integer literal. -/
def JNum.ofInt (i : Int) : JNum := ⟨i, 0⟩

/-! ## The JSON-LD internal representation -/

/-- §1.4 "JSON-LD internal representation": "arrays, maps, strings, numbers, booleans, and
null".  Maps are ordered entry lists. -/
inductive JValue where
  | null
  | bool (b : Bool)
  | num (n : JNum)
  | str (s : String)
  | arr (xs : List JValue)
  | obj (kvs : List (String × JValue))
  deriving Repr, Inhabited

/-- A map ([INFRA] map / §1.4 "JSON object") as an ordered entry list. -/
abbrev JObj := List (String × JValue)

mutual
/-- Structural equality of JSON values (key order significant). -/
def JValue.beq : JValue → JValue → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => a == b
  | .str a, .str b => a == b
  | .arr xs, .arr ys => JValue.beqList xs ys
  | .obj xs, .obj ys => JValue.beqObj xs ys
  | _, _ => false
/-- Pointwise equality of arrays. -/
def JValue.beqList : List JValue → List JValue → Bool
  | [], [] => true
  | x :: xs, y :: ys => JValue.beq x y && JValue.beqList xs ys
  | _, _ => false
/-- Pointwise equality of entry lists. -/
def JValue.beqObj : JObj → JObj → Bool
  | [], [] => true
  | (k, x) :: xs, (l, y) :: ys => k == l && JValue.beq x y && JValue.beqObj xs ys
  | _, _ => false
end

instance : BEq JValue := ⟨JValue.beq⟩

/-- `true` iff the value is a map. -/
def JValue.isMap : JValue → Bool
  | .obj _ => true
  | _ => false

/-- `true` iff the value is an array. -/
def JValue.isArray : JValue → Bool
  | .arr _ => true
  | _ => false

/-- `true` iff the value is null. -/
def JValue.isNull : JValue → Bool
  | .null => true
  | _ => false

/-- §1.4 "scalar": "A scalar is either a string, number, true, or false." -/
def JValue.isScalar : JValue → Bool
  | .str _ | .num _ | .bool _ => true
  | _ => false

/-- The string inside a string value. -/
def JValue.getStr? : JValue → Option String
  | .str s => some s
  | _ => none

/-- The entries of a map (empty for a non-map). -/
def JValue.asMap : JValue → JObj
  | .obj m => m
  | _ => []

/-- The entries of a map, if the value is one. -/
def JValue.asMap? : JValue → Option JObj
  | .obj m => some m
  | _ => none

/-- "Convert value into an array, if necessary". -/
def JValue.asArray : JValue → List JValue
  | .arr xs => xs
  | v => [v]

/-! ### Map operations -/

/-- Look up the value of entry `k`. -/
def JObj.get? (m : JObj) (k : String) : Option JValue :=
  match m with
  | [] => none
  | (k', v) :: rest => if k' == k then some v else JObj.get? rest k

/-- "map has an entry k". -/
def JObj.has (m : JObj) (k : String) : Bool := (m.get? k).isSome

/-- Set entry `k` to `v`: replace in place if present, otherwise append. -/
def JObj.set (m : JObj) (k : String) (v : JValue) : JObj :=
  if m.has k then m.map (fun e => if e.1 == k then (k, v) else e) else m ++ [(k, v)]

/-- Set entry `k` to `v` unless `k` is already an entry. -/
def JObj.setIfAbsent (m : JObj) (k : String) (v : JValue) : JObj :=
  if m.has k then m else m ++ [(k, v)]

/-- Remove entry `k`. -/
def JObj.erase (m : JObj) (k : String) : JObj := m.filter (fun e => e.1 != k)

/-- The keys, in order. -/
def JObj.keys (m : JObj) : List String := m.map (·.1)

/-- The value of entry `k` of a map value, if any. -/
def JValue.get? (v : JValue) (k : String) : Option JValue := v.asMap.get? k

/-- `v` is a map with entry `k`. -/
def JValue.has (v : JValue) (k : String) : Bool := v.asMap.has k

/-- The value of entry `k` of a map, as an array ("values"): empty if absent. -/
def JObj.values (m : JObj) (k : String) : List JValue :=
  match m.get? k with
  | some v => v.asArray
  | none => []

/-! ### Lexicographic order

"ordered lexicographically" (§4.1.2 steps 4, 7).  Modelling note: code-point order on
`Char.val`; the document does not fix the collation. -/

/-- Strict lexicographic order on character lists (code-point order). -/
def charListLt : List Char → List Char → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a.val < b.val then true else if a.val == b.val then charListLt as bs else false

/-- Strict lexicographic order on strings. -/
def strLt (a b : String) : Bool := charListLt a.toList b.toList

/-- Insert into a list sorted by `strLt` on `key`. -/
def insertSorted {α : Type} (key : α → String) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if strLt (key x) (key y) then x :: y :: ys else y :: insertSorted key x ys

/-- Stable insertion sort by a string key. -/
def sortBy {α : Type} (key : α → String) : List α → List α
  | [] => []
  | x :: xs => insertSorted key x (sortBy key xs)

/-- Strings in lexicographic order. -/
def sortStrings (xs : List String) : List String := sortBy id xs

/-- Map entries ordered lexicographically by key. -/
def sortEntries (m : JObj) : JObj := sortBy (·.1) m

/-- "ordered lexicographically ... if the optional ordered flag is true". -/
def orderedIf (ordered : Bool) (m : JObj) : JObj := if ordered then sortEntries m else m

/-- Strings ordered lexicographically if `ordered`. -/
def orderedStrings (ordered : Bool) (xs : List String) : List String :=
  if ordered then sortStrings xs else xs

/-! ### Equivalence of values

JSON-LD 1.1 API §7.2 "Two maps are considered equal if they have equivalent map entries":
equality with map-entry order ignored, array order significant. -/

mutual
/-- Sort every map by key, recursively (array order kept). -/
def JValue.normalize : JValue → JValue
  | .arr xs => .arr (JValue.normalizeList xs)
  | .obj kvs => .obj (sortEntries (JValue.normalizeObj kvs))
  | v => v
/-- Normalise each element. -/
def JValue.normalizeList : List JValue → List JValue
  | [] => []
  | x :: xs => JValue.normalize x :: JValue.normalizeList xs
/-- Normalise each entry value. -/
def JValue.normalizeObj : JObj → JObj
  | [] => []
  | (k, v) :: rest => (k, JValue.normalize v) :: JValue.normalizeObj rest
end

/-- Equivalence: equal up to the order of map entries. -/
def jEquiv (a b : JValue) : Bool := a.normalize == b.normalize

/-- `xs` contains an element equivalent to `x`. -/
def containsEquiv (xs : List JValue) (x : JValue) : Bool := xs.any (fun y => jEquiv y x)

/-! ### Serialisation and canonical form (used only to compare test results)

The framing test suite compares JSON documents where member order is not significant and,
except inside `@list`, array order is not significant either ("the order of values in
arrays is not significant unless in a list").  `JValue.canon` sorts maps by key and arrays
(other than `@list` values) by their serialisation. -/

/-- Decimal digits of a natural number. -/
def natDigits : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let acc := Char.ofNat (48 + n % 10) :: acc
    if n < 10 then acc else natDigits fuel (n / 10) acc

/-- A natural number in decimal. -/
def natToStr (n : Nat) : String := String.ofList (natDigits (n + 1) n [])

/-- An integer in decimal. -/
def intToStr (i : Int) : String :=
  match i with
  | .ofNat n => natToStr n
  | .negSucc n => "-" ++ natToStr (n + 1)

mutual
/-- A compact JSON-like rendering (injective enough for sorting test data). -/
def JValue.render : JValue → String
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .num n => intToStr n.mantissa ++ "e" ++ intToStr n.exponent
  | .str s => "\"" ++ s ++ "\""
  | .arr xs => "[" ++ JValue.renderList xs ++ "]"
  | .obj kvs => "{" ++ JValue.renderObj kvs ++ "}"
/-- Render array elements. -/
def JValue.renderList : List JValue → String
  | [] => ""
  | [x] => JValue.render x
  | x :: xs => JValue.render x ++ "," ++ JValue.renderList xs
/-- Render map entries. -/
def JValue.renderObj : JObj → String
  | [] => ""
  | [(k, v)] => "\"" ++ k ++ "\":" ++ JValue.render v
  | (k, v) :: rest => "\"" ++ k ++ "\":" ++ JValue.render v ++ "," ++ JValue.renderObj rest
end

mutual
/-- Canonical form for comparing test results: maps sorted by key; arrays sorted by their
rendering, except the value of an `@list` entry (`inList := true`). -/
def JValue.canon (inList : Bool) : JValue → JValue
  | .arr xs =>
    let ys := JValue.canonList xs
    if inList then .arr ys else .arr (sortBy JValue.render ys)
  | .obj kvs => .obj (sortEntries (JValue.canonObj kvs))
  | v => v
/-- Canonical form of array elements. -/
def JValue.canonList : List JValue → List JValue
  | [] => []
  | x :: xs => JValue.canon false x :: JValue.canonList xs
/-- Canonical form of map entries (an `@list` value keeps its order). -/
def JValue.canonObj : JObj → JObj
  | [] => []
  | (k, v) :: rest => (k, JValue.canon (k == "@list") v) :: JValue.canonObj rest
end

/-- Remove the first element of `ys` satisfying `p`, if any. -/
def removeFirst {α : Type} (p : α → Bool) : List α → Option (List α)
  | [] => none
  | y :: ys => if p y then some ys else (removeFirst p ys).map (y :: ·)

/-- Equality as JSON documents in the test-suite sense, with fuel (nesting depth): maps
compared entry by entry regardless of order; arrays compared as multisets, except the value of
an `@list` entry (`inList`), compared in order.  (Same relation as comparing `canon` forms,
computed without serialising, which keeps kernel evaluation small.) -/
def sameDocF : Nat → Bool → JValue → JValue → Bool
  | 0, _, _, _ => false
  | fuel + 1, inList, a, b =>
    match a, b with
    | .arr xs, .arr ys =>
      if inList then
        xs.length == ys.length && (xs.zip ys).all (fun p => sameDocF fuel false p.1 p.2)
      else
        let rest := xs.foldl (fun (acc : Option (List JValue)) x =>
          acc.bind (fun ys => removeFirst (fun y => sameDocF fuel false x y) ys)) (some ys)
        rest == some []
    | .obj xs, .obj ys =>
      xs.length == ys.length && xs.all (fun e =>
        match JObj.get? ys e.1 with
        | some w => sameDocF fuel (e.1 == "@list") e.2 w
        | none => false)
    | x, y => x == y

/-- Nesting depth (fuel bound for `sameDocF`). -/
def JValue.nest : JValue → Nat
  | .arr xs => 1 + nestList xs
  | .obj kvs => 1 + nestObj kvs
  | _ => 0
where
  nestList : List JValue → Nat
    | [] => 0
    | x :: xs => max (JValue.nest x) (nestList xs)
  nestObj : List (String × JValue) → Nat
    | [] => 0
    | (_, v) :: rest => max (JValue.nest v) (nestObj rest)

/-- Equality as JSON documents in the test-suite sense (maps unordered; arrays unordered
except `@list` values). -/
def JValue.sameDoc (a b : JValue) : Bool := sameDocF (a.nest + 1) false a b

/-! ## Lexical helpers -/

/-- JSON-LD 1.1 API §1.4 "blank node identifier": "Blank node identifiers begin with _:". -/
def isBlankNodeId (s : String) : Bool :=
  match s.toList with
  | '_' :: ':' :: _ => true
  | _ => false

/-- ASCII lower-casing ("normalized to lower case", §4.3 steps 1–2).  Modelling note:
language tags are ASCII ([BCP47] §2.1), so ASCII lower-casing is the full operation on
well-formed tags. -/
def toLowerAscii (s : String) : String :=
  String.ofList (s.toList.map (fun c => if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c))

/-! ## Keywords (§1.5) -/

/-- JSON-LD 1.1 §1.7 / §9.16: the keywords of the JSON-LD 1.1 syntax. -/
def syntaxKeywords : List String :=
  ["@base", "@container", "@context", "@direction", "@graph", "@id", "@import", "@included",
   "@index", "@json", "@language", "@list", "@nest", "@none", "@prefix", "@propagate",
   "@protected", "@reverse", "@set", "@type", "@value", "@version", "@vocab"]

/-- §1.5 "This specification adds a number of keywords (framing keywords)": `@default`,
`@embed`, `@explicit`, `@null`, `@omitDefault`, `@requireAll`. -/
def framingKeywords : List String :=
  ["@default", "@embed", "@explicit", "@null", "@omitDefault", "@requireAll"]

/-- JSON-LD 1.1 API §1.4.2: `@preserve` ("used in framing to preserve a value"). -/
def apiKeywords : List String := ["@preserve"]

/-- §1.4 "keyword": a JSON-LD keyword or a framing keyword. -/
def isKeyword (s : String) : Bool :=
  syntaxKeywords.contains s || framingKeywords.contains s || apiKeywords.contains s

/-- §1.5 values of `@embed`. -/
def embedValues : List String := ["@always", "@once", "@never"]

/-! ## The "add value" macro (JSON-LD 1.1 API §1.4.1) -/

/-- "add value" for a single non-array value, with the "as array" flag (steps 1, 3). -/
def addValueOne (object : JObj) (key : String) (value : JValue) (asArray : Bool) : JObj :=
  let object :=
    if asArray then
      match object.get? key with
      | none => object.set key (.arr [])
      | some (.arr _) => object
      | some orig => object.set key (.arr [orig])
    else object
  match object.get? key with
  | none => object.set key value
  | some (.arr xs) => object.set key (.arr (xs ++ [value]))
  | some orig => object.set key (.arr [orig, value])

/-- JSON-LD 1.1 API §1.4.1 "add value" (step 2: an array value is added element-wise). -/
def addValue (object : JObj) (key : String) (value : JValue) (asArray : Bool := false) : JObj :=
  match value with
  | .arr vs =>
    let object :=
      if asArray then
        match object.get? key with
        | none => object.set key (.arr [])
        | some (.arr _) => object
        | some orig => object.set key (.arr [orig])
      else object
    vs.foldl (fun o v => addValueOne o key v asArray) object
  | v => addValueOne object key v asArray

/-! ## Errors (§5.2) -/

/-- §5.2 `enum JsonLdFramingErrorCode { "invalid frame", "invalid @embed value" }`. -/
inductive JsonLdFramingErrorCode where
  /-- "invalid frame": "The frame is invalid." -/
  | invalidFrame
  /-- "invalid @embed value": "The value for @embed is not one recognized for the object
  embed flag." -/
  | invalidEmbedValue
  deriving Repr, BEq, DecidableEq, Inhabited

/-- §5.2 "JSON-LD Framing extends the error interface and codes defined in JSON-LD 1.1
Processing Algorithms and API": an aborted run carries a framing error code, an error code
of the JSON-LD 1.1 API (raised by an algorithm framing delegates to: expansion, context
processing, compaction, node map generation, document loading; carried as its code
string, e.g. `"conflicting indexes"`), or the modelling artefact "out of fuel". -/
inductive Err where
  | framing (c : JsonLdFramingErrorCode)
  | api (code : String)
  | outOfFuel
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The result monad of every algorithm. -/
abbrev M := Except Err

/-- "an invalid frame error has been detected and processing is aborted". -/
def invalidFrame {α : Type} : M α := .error (.framing .invalidFrame)

/-- "an invalid @embed value error has been detected and processing is aborted". -/
def invalidEmbedValue {α : Type} : M α := .error (.framing .invalidEmbedValue)

/-- The error code of a failed run, if any (for tests). -/
def errorOf {α : Type} : M α → Option Err
  | .error e => some e
  | .ok _ => none

/-! ## JSON serialisation (§5.1 step 22, [RFC8259])

§5.1 step 22: "Resolve the promise with compacted results, transforming compacted results from
the internal representation to a JSON serialization."  The serialisation follows [RFC8259]
§2–§7 (no insignificant whitespace): `"` and `\` are escaped, control characters U+0000–U+001F
use the short escapes of §7 where one exists and `\u00XX` otherwise; numbers are written as
`<mantissa>` or `<mantissa>e<exponent>` (the exact decimal of `JNum`; §6 allows the exponent
form).  Added in the completion pass (December 2026). -/

/-- A lower-case hexadecimal digit (0–15). -/
def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- [RFC8259] §7: the characters that encode one character of a string. -/
def escapeJsonChar (c : Char) : List Char :=
  if c == '"' then ['\\', '"']
  else if c == '\\' then ['\\', '\\']
  else if c.toNat == 8 then ['\\', 'b']
  else if c.toNat == 12 then ['\\', 'f']
  else if c.toNat == 10 then ['\\', 'n']
  else if c.toNat == 13 then ['\\', 'r']
  else if c.toNat == 9 then ['\\', 't']
  else if c.toNat < 32 then ['\\', 'u', '0', '0', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)]
  else [c]

/-- [RFC8259] §7: a string as a JSON string literal. -/
def jsonString (s : String) : String :=
  String.ofList ('"' :: (s.toList.flatMap escapeJsonChar ++ ['"']))

/-- [RFC8259] §6: a number. -/
def jsonNumber (n : JNum) : String :=
  intToStr n.mantissa ++ (if n.exponent == 0 then "" else "e" ++ intToStr n.exponent)

mutual
/-- §5.1 step 22: the JSON serialisation of a value of the internal representation. -/
def JValue.serialize : JValue → String
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .num n => jsonNumber n
  | .str s => jsonString s
  | .arr xs => "[" ++ JValue.serializeList xs ++ "]"
  | .obj kvs => "{" ++ JValue.serializeObj kvs ++ "}"
/-- Array elements, comma separated. -/
def JValue.serializeList : List JValue → String
  | [] => ""
  | [x] => JValue.serialize x
  | x :: xs => JValue.serialize x ++ "," ++ JValue.serializeList xs
/-- Members, comma separated. -/
def JValue.serializeObj : JObj → String
  | [] => ""
  | [(k, v)] => jsonString k ++ ":" ++ JValue.serialize v
  | (k, v) :: rest => jsonString k ++ ":" ++ JValue.serialize v ++ "," ++ JValue.serializeObj rest
end

/-! ## Structural facts -/

/-- Step 22: serialisation of a small document with an escaped quote, a number and null. -/
theorem serialize_example :
    (JValue.obj [("@id", .str "a\"b"), ("p", .arr [.num (JNum.ofInt 3), .null, .bool true]),
      ("q", .num ⟨25, -1⟩)]).serialize =
    "{\"@id\":\"a\\\"b\",\"p\":[3,null,true],\"q\":25e-1}" := by decide

/-- Step 22: a control character is written as a `\u00XX` escape, a newline as `\n`. -/
theorem serialize_control :
    (JValue.str (String.ofList [Char.ofNat 1, Char.ofNat 10])).serialize = "\"\\u0001\\n\"" := by
  decide

theorem keywords_include_framing : framingKeywords.all isKeyword = true := by decide
theorem framingKeywords_length : framingKeywords.length = 6 := by decide
theorem isBlankNodeId_b0 : isBlankNodeId "_:b0" = true := by decide
theorem isBlankNodeId_iri : isBlankNodeId "http://ex/a" = false := by decide
theorem toLowerAscii_ex : toLowerAscii "el-Latn" = "el-latn" := by decide
theorem natToStr_ex : natToStr 120 = "120" := by decide

/-- add value with as-array on a missing key gives a singleton array. -/
theorem addValue_new :
    (JValue.obj (addValue [] "p" (.str "v") true) == .obj [("p", .arr [.str "v"])]) = true := by
  decide

/-- Canonical comparison ignores array order outside `@list` but not inside it. -/
theorem sameDoc_unordered :
    (JValue.arr [.str "a", .str "b"]).sameDoc (.arr [.str "b", .str "a"]) = true := by decide
theorem sameDoc_list_ordered :
    (JValue.obj [("@list", .arr [.str "a", .str "b"])]).sameDoc
      (.obj [("@list", .arr [.str "b", .str "a"])]) = false := by decide

end Owl2Verify.SemWeb.Full.JsonLdFraming
