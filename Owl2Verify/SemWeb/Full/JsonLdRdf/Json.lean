/-
JSON-LD 1.1 Processing Algorithms and API (W3C Recommendation 16 July 2020),
https://www.w3.org/TR/json-ld11-api/ — second half (sections 4.3, 4.4, 6, 7, 8, and the
compact/flatten/toRdf/fromRdf methods of 9.1).

Part 1: the JSON-LD internal representation (§1.4 "JSON-LD internal representation": arrays,
maps, strings, numbers, booleans, null), map helpers, the `add value` macro (§1.4.1), JSON-LD
keywords, the processor options used by these algorithms (§9.3), the error codes raised by them
(§9.6.2) and the parameters the document delegates to other specifications (number formatting
of §8.6, JSON canonicalisation, JSON parsing, well-formedness of IRIs, blank node labels and
language tags).

Modelling notes.
* Maps are ordered key-value lists (`List (String × JValue)`); keys are kept unique by the
  helper `mset`, which replaces an existing entry in place and appends a new one at the end,
  so "insertion order" is the iteration order when the `ordered` flag is false.
* Numbers are exact decimals `mantissa × 10^exponent` (`JNum`). This is the value written in
  the JSON text; the specification's "long or double" internal representation and IEEE
  rounding are behind the `NumberFormatting` parameter.
* Strings are core `String`s, but every string helper below works on `String.toList`, so that
  the kernel can evaluate the algorithms on concrete inputs (`rfl`/`decide` checks).
-/

namespace Owl2Verify.SemWeb.Full.JsonLdRdf

/-! ## §1.4 Terminology: the internal representation -/

/-- §1.4 "number": a JSON number, represented exactly as `mantissa × 10^exponent`. -/
structure JNum where
  mantissa : Int
  exponent : Int
deriving Repr, DecidableEq, Inhabited

/-- §1.4 "JSON-LD internal representation": "arrays, maps, strings, numbers, booleans, and
null". Maps ("JSON object ... described as a map ... composed of entries with key/value
pairs") are ordered key-value lists. -/
inductive JValue where
  | null
  | bool (b : Bool)
  | num (n : JNum)
  | str (s : String)
  | arr (xs : List JValue)
  | obj (kvs : List (String × JValue))
deriving Repr, Inhabited

/-- A map of the internal representation. -/
abbrev JMap := List (String × JValue)

mutual
/-- Decidable equality of JSON values (structural, so that `decide` can evaluate it). -/
def JValue.decEq : (a b : JValue) → Decidable (a = b)
  | .null, .null => isTrue rfl
  | .bool x, .bool y =>
    if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
  | .num x, .num y =>
    if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
  | .str x, .str y =>
    if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
  | .arr xs, .arr ys =>
    match JValue.decEqList xs ys with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun e => by cases e; exact h rfl)
  | .obj xs, .obj ys =>
    match JValue.decEqMap xs ys with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun e => by cases e; exact h rfl)
  | .null, (.bool _) => isFalse (fun e => by cases e)
  | .null, (.num _) => isFalse (fun e => by cases e)
  | .null, (.str _) => isFalse (fun e => by cases e)
  | .null, (.arr _) => isFalse (fun e => by cases e)
  | .null, (.obj _) => isFalse (fun e => by cases e)
  | (.bool _), .null => isFalse (fun e => by cases e)
  | (.bool _), (.num _) => isFalse (fun e => by cases e)
  | (.bool _), (.str _) => isFalse (fun e => by cases e)
  | (.bool _), (.arr _) => isFalse (fun e => by cases e)
  | (.bool _), (.obj _) => isFalse (fun e => by cases e)
  | (.num _), .null => isFalse (fun e => by cases e)
  | (.num _), (.bool _) => isFalse (fun e => by cases e)
  | (.num _), (.str _) => isFalse (fun e => by cases e)
  | (.num _), (.arr _) => isFalse (fun e => by cases e)
  | (.num _), (.obj _) => isFalse (fun e => by cases e)
  | (.str _), .null => isFalse (fun e => by cases e)
  | (.str _), (.bool _) => isFalse (fun e => by cases e)
  | (.str _), (.num _) => isFalse (fun e => by cases e)
  | (.str _), (.arr _) => isFalse (fun e => by cases e)
  | (.str _), (.obj _) => isFalse (fun e => by cases e)
  | (.arr _), .null => isFalse (fun e => by cases e)
  | (.arr _), (.bool _) => isFalse (fun e => by cases e)
  | (.arr _), (.num _) => isFalse (fun e => by cases e)
  | (.arr _), (.str _) => isFalse (fun e => by cases e)
  | (.arr _), (.obj _) => isFalse (fun e => by cases e)
  | (.obj _), .null => isFalse (fun e => by cases e)
  | (.obj _), (.bool _) => isFalse (fun e => by cases e)
  | (.obj _), (.num _) => isFalse (fun e => by cases e)
  | (.obj _), (.str _) => isFalse (fun e => by cases e)
  | (.obj _), (.arr _) => isFalse (fun e => by cases e)
/-- Decidable equality of arrays. -/
def JValue.decEqList : (xs ys : List JValue) → Decidable (xs = ys)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun e => by cases e)
  | _ :: _, [] => isFalse (fun e => by cases e)
  | x :: xs, y :: ys =>
    match JValue.decEq x y, JValue.decEqList xs ys with
    | isTrue h1, isTrue h2 => isTrue (h1 ▸ h2 ▸ rfl)
    | isFalse h1, _ => isFalse (fun e => by cases e; exact h1 rfl)
    | _, isFalse h2 => isFalse (fun e => by cases e; exact h2 rfl)
/-- Decidable equality of maps (as ordered lists). -/
def JValue.decEqMap : (xs ys : JMap) → Decidable (xs = ys)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun e => by cases e)
  | _ :: _, [] => isFalse (fun e => by cases e)
  | (k, x) :: xs, (l, y) :: ys =>
    if hk : k = l then
      match JValue.decEq x y, JValue.decEqMap xs ys with
      | isTrue h1, isTrue h2 => isTrue (hk ▸ h1 ▸ h2 ▸ rfl)
      | isFalse h1, _ => isFalse (fun e => by cases e; exact h1 rfl)
      | _, isFalse h2 => isFalse (fun e => by cases e; exact h2 rfl)
    else isFalse (fun e => by cases e; exact hk rfl)
end

instance : DecidableEq JValue := JValue.decEq

/-- Decidable equality of `Except` values (used by the validation checks). -/
instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
  | .ok _, .error _ => isFalse (fun e => by cases e)
  | .error _, .ok _ => isFalse (fun e => by cases e)

mutual
/-- Nesting depth of a JSON value (used to size fuel). -/
def JValue.depth : JValue → Nat
  | .arr xs => depthList xs + 1
  | .obj kvs => depthMap kvs + 1
  | _ => 1
/-- Nesting depth of an array body. -/
def depthList : List JValue → Nat
  | [] => 0
  | x :: xs => max x.depth (depthList xs)
/-- Nesting depth of a map body. -/
def depthMap : JMap → Nat
  | [] => 0
  | (_, x) :: xs => max x.depth (depthMap xs)
end

/-! ### String helpers (on `List Char`, kernel-reducible) -/

/-- ASCII lower-casing of one character. -/
def lowerChar (c : Char) : Char :=
  if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- "normalized to lower case" (§4.3, §6.2, §8.2). Language tags and base directions are
ASCII, so ASCII lower-casing is the full operation for them. -/
def toLower (s : String) : String := String.ofList (s.toList.map lowerChar)

/-- `s` begins with `p`. -/
def startsWith (s p : String) : Bool := p.toList.isPrefixOf s.toList

/-- The substring of `s` after its first `n` characters. -/
def dropChars (s : String) (n : Nat) : String := String.ofList (s.toList.drop n)

/-- `s` contains the character `c`. -/
def hasChar (s : String) (c : Char) : Bool := s.toList.contains c

/-- The part of `s` before the first `c`, if `c` occurs. -/
def beforeChar (s : String) (c : Char) : Option String :=
  if s.toList.contains c then some (String.ofList (s.toList.takeWhile (· ≠ c))) else none

/-- The part of `s` from the first `c` (inclusive) to the end, if `c` occurs. -/
def fromChar (s : String) (c : Char) : Option String :=
  if s.toList.contains c then some (String.ofList (s.toList.dropWhile (· ≠ c))) else none

/-- The part of `s` after the first `c` (exclusive), if `c` occurs. -/
def afterChar (s : String) (c : Char) : Option String :=
  if s.toList.contains c then some (String.ofList ((s.toList.dropWhile (· ≠ c)).drop 1))
  else none

/-- Lexicographic order on strings ("lexicographically least", "ordered lexicographically"):
code-point order, as decided by core `String` `<`. -/
def strLt (a b : String) : Bool := decide (a < b)

/-- Insert into a sorted list of strings. -/
def insertSorted (x : String) : List String → List String
  | [] => [x]
  | y :: ys => if strLt x y then x :: y :: ys else y :: insertSorted x ys

/-- Sort strings lexicographically (insertion sort). -/
def sortStrings (xs : List String) : List String := xs.foldr insertSorted []

/-- Insert into a list of pairs sorted by key. -/
def insertSortedBy {α : Type} (x : String × α) : List (String × α) → List (String × α)
  | [] => [x]
  | y :: ys => if strLt x.1 y.1 then x :: y :: ys else y :: insertSortedBy x ys

/-- Sort key-value pairs by key ("ordered lexicographically by key"). -/
def sortByKey {α : Type} (xs : List (String × α)) : List (String × α) :=
  xs.foldr insertSortedBy []

/-- Sort by key only when `ordered` is true ("ordered lexicographically ... if ordered is
true"); otherwise keep insertion order. -/
def orderedIf {α : Type} (ordered : Bool) (xs : List (String × α)) : List (String × α) :=
  if ordered then sortByKey xs else xs

/-- "Ordered by shortest term first (breaking ties by choosing the lexicographically least
term)" (§4.3 step 3). -/
def shortLexLt (a b : String) : Bool :=
  a.length < b.length || (a.length == b.length && strLt a b)

/-- Insertion for `sortShortLex`. -/
def insertShortLex {α : Type} (x : String × α) : List (String × α) → List (String × α)
  | [] => [x]
  | y :: ys => if shortLexLt x.1 y.1 then x :: y :: ys else y :: insertShortLex x ys

/-- Sort by shortest key, ties lexicographically. -/
def sortShortLex {α : Type} (xs : List (String × α)) : List (String × α) :=
  xs.foldr insertShortLex []

/-! ### Natural numbers and integers as decimal strings -/

/-- Decimal digits of a natural number (most significant first), by fuel = the number
itself (each step divides by 10). -/
def natDigitsAux : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let acc' := Char.ofNat (48 + n % 10) :: acc
    if n < 10 then acc' else natDigitsAux fuel (n / 10) acc'

/-- Decimal representation of a natural number. -/
def natToDigits (n : Nat) : List Char := natDigitsAux (n + 1) n []

/-- Decimal string of a natural number. -/
def natToStr (n : Nat) : String := String.ofList (natToDigits n)

/-- Decimal string of an integer, with a leading minus sign when negative. -/
def intToStr (i : Int) : String :=
  if i < 0 then "-" ++ natToStr i.natAbs else natToStr i.natAbs

/-! ### Map helpers -/

/-- Value of entry `k` of a map. -/
def mget (m : JMap) (k : String) : Option JValue :=
  match m.find? (fun p => p.1 == k) with
  | some p => some p.2
  | none => none

/-- `k` is an entry of the map. -/
def mhas (m : JMap) (k : String) : Bool := m.any (fun p => p.1 == k)

/-- Set entry `k` to `v`: replace in place if present, otherwise append. -/
def mset (m : JMap) (k : String) (v : JValue) : JMap :=
  if mhas m k then m.map (fun p => if p.1 == k then (k, v) else p) else m ++ [(k, v)]

/-- Set entry `k` to `v` only if `k` is not yet an entry ("If ... does not have an entry ...,
create one and set its value to ..."). -/
def msetIfAbsent (m : JMap) (k : String) (v : JValue) : JMap :=
  if mhas m k then m else m ++ [(k, v)]

/-- Remove entry `k`. -/
def mremove (m : JMap) (k : String) : JMap := m.filter (fun p => p.1 != k)

/-- Keys of a map. -/
def mkeys (m : JMap) : List String := m.map (·.1)

/-- The map body of a value, if it is a map. -/
def JValue.asMap? : JValue → Option JMap
  | .obj m => some m
  | _ => none

/-- The map body of a value, or the empty map. -/
def JValue.asMap : JValue → JMap
  | .obj m => m
  | _ => []

/-- The string of a value, if it is a string. -/
def JValue.asStr? : JValue → Option String
  | .str s => some s
  | _ => none

/-- The array of a value: an array's items, or a one-element array for anything else. -/
def JValue.asArray : JValue → List JValue
  | .arr xs => xs
  | v => [v]

/-- Entry `k` of a value that is a map. -/
def JValue.get? (v : JValue) (k : String) : Option JValue :=
  match v with
  | .obj m => mget m k
  | _ => none

/-- A value is a map having entry `k`. -/
def JValue.has (v : JValue) (k : String) : Bool :=
  match v with
  | .obj m => mhas m k
  | _ => false

/-- String entry `k` of a map value. -/
def JValue.getStr? (v : JValue) (k : String) : Option String :=
  match v.get? k with
  | some (.str s) => some s
  | _ => none

/-- §1.4 "map". -/
def JValue.isMap : JValue → Bool
  | .obj _ => true
  | _ => false

/-- §1.4 "array". -/
def JValue.isArray : JValue → Bool
  | .arr _ => true
  | _ => false

/-- §1.4 "scalar": "A scalar is either a string, number, true, or false." -/
def JValue.isScalar : JValue → Bool
  | .str _ | .num _ | .bool _ => true
  | _ => false

/-- The keys of a map value. -/
def JValue.keys (v : JValue) : List String := mkeys v.asMap

/-- A map value whose keys are all among `allowed`. -/
def JValue.keysWithin (v : JValue) (allowed : List String) : Bool :=
  v.keys.all (fun k => allowed.contains k)

/-! ### Numbers -/

/-- `10^n`. -/
def pow10 (n : Nat) : Nat := 10 ^ n

/-- §8.2 step 10 / §8.6: "a number with a non-zero fractional part (the result of a modulo-1
operation)". -/
def JNum.hasNonZeroFraction (n : JNum) : Bool :=
  if n.exponent ≥ 0 then false
  else n.mantissa.natAbs % pow10 n.exponent.natAbs != 0

/-- §8.2 step 10: "an absolute value greater or equal to 10^21". -/
def JNum.absGe1e21 (n : JNum) : Bool :=
  if n.exponent ≥ 0 then decide (n.mantissa.natAbs * pow10 n.exponent.natAbs ≥ pow10 21)
  else decide (n.mantissa.natAbs ≥ pow10 21 * pow10 n.exponent.natAbs)

/-- Numeric value equality of two decimals (`1.0` equals `1`). -/
def JNum.eqv (a b : JNum) : Bool :=
  let e := min a.exponent b.exponent
  a.mantissa * (pow10 (a.exponent - e).toNat : Int) ==
    b.mantissa * (pow10 (b.exponent - e).toNat : Int)

/-- A number with integral value (no non-zero fractional part) as an integer. -/
def JNum.toInt (n : JNum) : Int :=
  if n.exponent ≥ 0 then n.mantissa * (pow10 n.exponent.natAbs : Int)
  else n.mantissa / (pow10 n.exponent.natAbs : Int)

/-! ### Equivalence ("Two maps are considered equal if they have equivalent map entries") -/

/-- Equivalence of internal-representation values used by Node Map Generation (§7.2 steps
4.1.2, 6.5.2, 6.6.2.2) and Serialize RDF as JSON-LD (§8.4 step 5.7.8): maps are equal if
they have equivalent entries (order ignored); arrays are compared item by item; numbers by
numeric value. Fuel bounds the recursion (the depth of the arguments suffices). -/
def jEquivF : Nat → JValue → JValue → Bool
  | 0, _, _ => false
  | _ + 1, .null, .null => true
  | _ + 1, .bool a, .bool b => a == b
  | _ + 1, .num a, .num b => a.eqv b
  | _ + 1, .str a, .str b => a == b
  | n + 1, .arr xs, .arr ys =>
    xs.length == ys.length && (List.zip xs ys).all (fun p => jEquivF n p.1 p.2)
  | n + 1, .obj xs, .obj ys =>
    xs.length == ys.length &&
      xs.all (fun p => match mget ys p.1 with
        | some w => jEquivF n p.2 w
        | none => false)
  | _ + 1, _, _ => false

/-- Equivalence with fuel given by the depth of the first argument. -/
def jEquiv (a b : JValue) : Bool := jEquivF (a.depth + 1) a b

/-- "If there is no item equivalent to ..." -/
def containsEquiv (xs : List JValue) (v : JValue) : Bool := xs.any (fun x => jEquiv x v)

/-- Index of the first item equivalent to `v`. -/
def indexOfEquiv (xs : List JValue) (v : JValue) : Option Nat := xs.findIdx? (fun x => jEquiv x v)

/-! ## §1.4.1 Algorithm Terms: add value -/

/-- §1.4.1 "add value", step 2/3 for a single (non-array) value. -/
def addValueOne (object : JMap) (key : String) (value : JValue) : JMap :=
  match mget object key with
  | none => mset object key value
  | some (.arr xs) => mset object key (.arr (xs ++ [value]))
  | some orig => mset object key (.arr [orig, value])

/-- §1.4.1 "add value": "Used as a macro within various algorithms as a way to add a value to
an entry in a map (object) using a specified key. The invocation may include an as array flag
defaulting to false."
1. If as array is true and the value of key in object does not exist or is not an array, set it
   to a new array containing any original value.
2. If value is an array, then for each element v in value, use add value recursively ...
3. Otherwise: add value as the value of key, or append to the (array-converted) value. -/
def addValue (object : JMap) (key : String) (value : JValue) (asArray : Bool := false) : JMap :=
  let object :=
    if asArray then
      match mget object key with
      | none => mset object key (.arr [])
      | some (.arr _) => object
      | some orig => mset object key (.arr [orig])
    else object
  match value with
  | .arr vs => vs.foldl (fun o v => addValueOne o key v) object
  | v => addValueOne object key v

/-! ## §1.4.2 / JSON-LD 1.1 keywords -/

/-- The keywords of JSON-LD 1.1 (JSON-LD 1.1 §1.7) together with `@preserve` (§1.4.2 of this
document). Used by "if property is a keyword" (§7.3, §8.1 step 1.3.2.2). -/
def keywords : List String :=
  ["@base", "@container", "@context", "@direction", "@graph", "@id", "@import", "@included",
   "@index", "@json", "@language", "@list", "@nest", "@none", "@prefix", "@propagate",
   "@protected", "@reverse", "@set", "@type", "@value", "@version", "@vocab", "@preserve",
   "@default", "@embed", "@explicit", "@omitDefault", "@requireAll"]

/-- "keyword". -/
def isKeyword (s : String) : Bool := keywords.contains s

/-- §1.4 "blank node identifier": "Blank node identifiers begin with _:." -/
def isBlankNodeId (s : String) : Bool := startsWith s "_:"

/-! ### Object kinds (§1.4) -/

/-- §1.4 "value object": "a map that has an @value entry". -/
def JValue.isValueObject (v : JValue) : Bool := v.has "@value"

/-- §1.4 "list object": "a map that has a @list key. It may also have an @index key, but no
other entries." -/
def JValue.isListObject (v : JValue) : Bool :=
  v.has "@list" && v.keysWithin ["@list", "@index"]

/-- §1.4 "graph object": "When expanded, a graph object must have an @graph entry, and may
also have @id, and @index entries." -/
def JValue.isGraphObject (v : JValue) : Bool :=
  v.has "@graph" && v.keysWithin ["@graph", "@id", "@index"]

/-- §1.4 "simple graph object": "a graph object which does not have an @id entry". -/
def JValue.isSimpleGraphObject (v : JValue) : Bool := v.isGraphObject && !v.has "@id"

/-- §1.4 "node object" (for expanded input): a map that has none of `@value`, `@list`,
`@set`. This is the test the algorithms of §7–§8 apply to items of an expanded document; the
full terminology entry is `JValue.isNodeObjectDef`. -/
def JValue.isNodeObject (v : JValue) : Bool :=
  v.isMap && !v.has "@value" && !v.has "@list" && !v.has "@set"

/-- §1.4 "node object", the whole terminology entry: "A map is a node object if it exists
outside of the JSON-LD context and: it does not contain the @value, @list, or @set keywords,
or it is not the top-most map in the JSON-LD document consisting of no other entries than
@graph and @context." The two position conditions are arguments (`insideContext`: the map
occurs inside a `@context` value; `topMost`: it is the top-most map of the document). The
"or" is read as "and", as in the normative grammar of JSON-LD 1.1 Syntax §9.2 (read
literally, "or" would make almost every map a node object; JSON-LD review NJLD-9). -/
def JValue.isNodeObjectDef (v : JValue) (insideContext topMost : Bool) : Bool :=
  v.isMap && !insideContext &&
    (!v.has "@value" && !v.has "@list" && !v.has "@set") &&
    !(topMost && v.keysWithin ["@graph", "@context"])

/-! ## §9.6 Error handling -/

/-- §9.6.2 "enum JsonLdErrorCode": "the collection of valid JSON-LD error codes" (all 49
values, in the order of the WebIDL enumeration). -/
inductive JsonLdErrorCode where
  | collidingKeywords | conflictingIndexes | contextOverflow | cyclicIriMapping
  | invalidIdValue | invalidImportValue | invalidIncludedValue | invalidIndexValue
  | invalidNestValue | invalidPrefixValue | invalidPropagateValue | invalidProtectedValue
  | invalidReverseValue | invalidVersionValue | invalidBaseDirection | invalidBaseIri
  | invalidContainerMapping | invalidContextEntry | invalidContextNullification
  | invalidDefaultLanguage | invalidIriMapping | invalidJsonLiteral | invalidKeywordAlias
  | invalidLanguageMapValue | invalidLanguageMapping | invalidLanguageTaggedString
  | invalidLanguageTaggedValue | invalidLocalContext | invalidRemoteContext
  | invalidReversePropertyMap | invalidReversePropertyValue | invalidReverseProperty
  | invalidScopedContext | invalidScriptElement | invalidSetOrListObject
  | invalidTermDefinition | invalidTypeMapping | invalidTypeValue | invalidTypedValue
  | invalidValueObjectValue | invalidValueObject | invalidVocabMapping
  | iriConfusedWithPrefix | keywordRedefinition | loadingDocumentFailed
  | loadingRemoteContextFailed | multipleContextLinkHeaders | processingModeConflict
  | protectedTermRedefinition
deriving Repr, DecidableEq, Inhabited

/-- §9.6.2 the string value of each error code, as written in the WebIDL enumeration. -/
def JsonLdErrorCode.toStr : JsonLdErrorCode → String
  | .collidingKeywords => "colliding keywords"
  | .conflictingIndexes => "conflicting indexes"
  | .contextOverflow => "context overflow"
  | .cyclicIriMapping => "cyclic IRI mapping"
  | .invalidIdValue => "invalid @id value"
  | .invalidImportValue => "invalid @import value"
  | .invalidIncludedValue => "invalid @included value"
  | .invalidIndexValue => "invalid @index value"
  | .invalidNestValue => "invalid @nest value"
  | .invalidPrefixValue => "invalid @prefix value"
  | .invalidPropagateValue => "invalid @propagate value"
  | .invalidProtectedValue => "invalid @protected value"
  | .invalidReverseValue => "invalid @reverse value"
  | .invalidVersionValue => "invalid @version value"
  | .invalidBaseDirection => "invalid base direction"
  | .invalidBaseIri => "invalid base IRI"
  | .invalidContainerMapping => "invalid container mapping"
  | .invalidContextEntry => "invalid context entry"
  | .invalidContextNullification => "invalid context nullification"
  | .invalidDefaultLanguage => "invalid default language"
  | .invalidIriMapping => "invalid IRI mapping"
  | .invalidJsonLiteral => "invalid JSON literal"
  | .invalidKeywordAlias => "invalid keyword alias"
  | .invalidLanguageMapValue => "invalid language map value"
  | .invalidLanguageMapping => "invalid language mapping"
  | .invalidLanguageTaggedString => "invalid language-tagged string"
  | .invalidLanguageTaggedValue => "invalid language-tagged value"
  | .invalidLocalContext => "invalid local context"
  | .invalidRemoteContext => "invalid remote context"
  | .invalidReversePropertyMap => "invalid reverse property map"
  | .invalidReversePropertyValue => "invalid reverse property value"
  | .invalidReverseProperty => "invalid reverse property"
  | .invalidScopedContext => "invalid scoped context"
  | .invalidScriptElement => "invalid script element"
  | .invalidSetOrListObject => "invalid set or list object"
  | .invalidTermDefinition => "invalid term definition"
  | .invalidTypeMapping => "invalid type mapping"
  | .invalidTypeValue => "invalid type value"
  | .invalidTypedValue => "invalid typed value"
  | .invalidValueObjectValue => "invalid value object value"
  | .invalidValueObject => "invalid value object"
  | .invalidVocabMapping => "invalid vocab mapping"
  | .iriConfusedWithPrefix => "IRI confused with prefix"
  | .keywordRedefinition => "keyword redefinition"
  | .loadingDocumentFailed => "loading document failed"
  | .loadingRemoteContextFailed => "loading remote context failed"
  | .multipleContextLinkHeaders => "multiple context link headers"
  | .processingModeConflict => "processing mode conflict"
  | .protectedTermRedefinition => "protected term redefinition"

/-- All 49 error codes, in enumeration order. -/
def JsonLdErrorCode.all : List JsonLdErrorCode :=
  [.collidingKeywords, .conflictingIndexes, .contextOverflow, .cyclicIriMapping,
   .invalidIdValue, .invalidImportValue, .invalidIncludedValue, .invalidIndexValue,
   .invalidNestValue, .invalidPrefixValue, .invalidPropagateValue, .invalidProtectedValue,
   .invalidReverseValue, .invalidVersionValue, .invalidBaseDirection, .invalidBaseIri,
   .invalidContainerMapping, .invalidContextEntry, .invalidContextNullification,
   .invalidDefaultLanguage, .invalidIriMapping, .invalidJsonLiteral, .invalidKeywordAlias,
   .invalidLanguageMapValue, .invalidLanguageMapping, .invalidLanguageTaggedString,
   .invalidLanguageTaggedValue, .invalidLocalContext, .invalidRemoteContext,
   .invalidReversePropertyMap, .invalidReversePropertyValue, .invalidReverseProperty,
   .invalidScopedContext, .invalidScriptElement, .invalidSetOrListObject,
   .invalidTermDefinition, .invalidTypeMapping, .invalidTypeValue, .invalidTypedValue,
   .invalidValueObjectValue, .invalidValueObject, .invalidVocabMapping,
   .iriConfusedWithPrefix, .keywordRedefinition, .loadingDocumentFailed,
   .loadingRemoteContextFailed, .multipleContextLinkHeaders, .processingModeConflict,
   .protectedTermRedefinition]

/-- The error code with a given string, if any. -/
def JsonLdErrorCode.ofStr? (s : String) : Option JsonLdErrorCode :=
  JsonLdErrorCode.all.find? (fun c => c.toStr == s)

/-- Errors raised in sections 6–9, plus errors returned by the context-processing parameter
and `outOfFuel` (a modelling artefact: the fuel bound was too small). -/
inductive JsonLdError where
  /-- §6.1 step 12.7.2.1 / 12.8.2.1 "invalid @nest value". -/
  | invalidNestValue
  /-- §6.2 step 9 "IRI confused with prefix". -/
  | iriConfusedWithPrefix
  /-- §7.2 step 6.8 "conflicting indexes". -/
  | conflictingIndexes
  /-- §8.5 step 5 "invalid JSON literal". -/
  | invalidJsonLiteral
  /-- §8.4 step 6.1.6.3 "invalid language-tagged string". -/
  | invalidLanguageTaggedString
  /-- §8.4 step 6.1.6.4 "invalid base direction". -/
  | invalidBaseDirection
  /-- §9.1 expand() step 4, §9.5.1 steps 2, 4, 6.1 "loading document failed". -/
  | loadingDocumentFailed
  /-- §9.5.2 step 1 "invalid script element". -/
  | invalidScriptElement
  /-- An error reported by a delegated algorithm (context processing, expansion, a document
  loader, or the JSON canonicalisation of §8.2 step 8, which RFC 8785 §3.2.2.3 requires to
  "terminate with an appropriate error" for a number that is not finite). -/
  | delegated (code : String)
  /-- Modelling artefact: recursion fuel exhausted. -/
  | outOfFuel
deriving Repr, DecidableEq, Inhabited

/-- §9.6.1 "dictionary JsonLdError { JsonLdErrorCode code; USVString? message = null; }":
the code of an error (`none` for `outOfFuel` and for a delegated error whose text is not one of
the 49 codes). Messages are "outside the scope of this specification" and not modelled. -/
def JsonLdError.code? : JsonLdError → Option JsonLdErrorCode
  | .invalidNestValue => some .invalidNestValue
  | .iriConfusedWithPrefix => some .iriConfusedWithPrefix
  | .conflictingIndexes => some .conflictingIndexes
  | .invalidJsonLiteral => some .invalidJsonLiteral
  | .invalidLanguageTaggedString => some .invalidLanguageTaggedString
  | .invalidBaseDirection => some .invalidBaseDirection
  | .loadingDocumentFailed => some .loadingDocumentFailed
  | .invalidScriptElement => some .invalidScriptElement
  | .delegated c => JsonLdErrorCode.ofStr? c
  | .outOfFuel => none

/-! ## §9.4 Remote document and context retrieval (data types) -/

/-- §9.4.3 `RemoteDocument.document`: "The retrieved document. This can either be the raw
payload or the already parsed document." -/
inductive RemoteDocumentBody where
  | raw (payload : String)
  | parsed (document : JValue)
deriving Repr, Inhabited

/-- §9.4.3 "interface RemoteDocument { contentType; contextUrl; document; documentUrl;
profile }". `contentType` is "exclusive of any optional parameters". -/
structure RemoteDocument where
  contentType : Option String := none
  contextUrl : Option String := none
  document : RemoteDocumentBody
  documentUrl : String
  profile : Option String := none
deriving Repr, Inhabited

/-- §9.4.2 "dictionary LoadDocumentOptions { boolean extractAllScripts = false; USVString
profile = null; (USVString or sequence<USVString>) requestProfile = null; }" (a single
`requestProfile` string is the one-element list; null is the empty list). -/
structure LoadDocumentOptions where
  extractAllScripts : Bool := false
  profile : Option String := none
  requestProfile : List String := []
deriving Repr, Inhabited

/-- §9.4.1 "callback LoadDocumentCallback = Promise<RemoteDocument> (USVString url, optional
LoadDocumentOptions? options)". The promise is modelled by `Except` (rejection = error). -/
abbrev LoadDocumentCallback := String → LoadDocumentOptions → Except JsonLdError RemoteDocument

/-! ## §9.3 JsonLdOptions -/

/-- §9.3 `rdfDirection`: "i18n-datatype" or "compound-literal". -/
inductive RdfDirection where
  | i18nDatatype
  | compoundLiteral
deriving Repr, DecidableEq, Inhabited

/-- §9.3 "dictionary JsonLdOptions", all thirteen members with their WebIDL defaults.
`expandContext` ("(JsonLdRecord? or USVString)") is a map or a string value; `documentLoader`
is an optional callback ("otherwise, if not specified, the processor's built-in loader is
used"). The `processingMode` string is kept as given ("If set to another value, the JSON-LD
processor is allowed to extend or modify the algorithms"). -/
structure JsonLdOptions where
  base : Option String := none
  compactArrays : Bool := true
  compactToRelative : Bool := true
  documentLoader : Option LoadDocumentCallback := none
  expandContext : Option JValue := none
  extractAllScripts : Bool := false
  frameExpansion : Bool := false
  ordered : Bool := false
  processingMode : String := "json-ld-1.1"
  produceGeneralizedRdf : Bool := true
  rdfDirection : Option RdfDirection := none
  useNativeTypes : Bool := false
  useRdfType : Bool := false
deriving Inhabited

/-- §9.3 `rdfDirection` "USVString? rdfDirection = null": the option values "i18n-datatype"
and "compound-literal". -/
def RdfDirection.ofStr? : String → Option RdfDirection
  | "i18n-datatype" => some .i18nDatatype
  | "compound-literal" => some .compoundLiteral
  | _ => none

/-! ## Parameters delegated to other specifications -/

/-- §8.6 Data Round Tripping, the parts that depend on IEEE-754 doubles and on the XML Schema
lexical spaces. -/
structure NumberFormatting where
  /-- "canonical lexical form of an xsd:double as defined in [XMLSCHEMA11-2]": mantissa, `E`,
  exponent, with "the mantissa ... rounded to 15 digits after the decimal point". -/
  toDoubleLexical : JNum → String
  /-- "canonical lexical form of an xsd:integer": "a finite-length sequence of decimal digits
  (0-9) with an optional leading minus sign; leading zeros are prohibited". -/
  toIntegerLexical : JNum → String
  /-- §8.5 step 2.4.3: "if ... its lexical form is a valid xsd:integer or xsd:double according
  [XMLSCHEMA11-2], set converted value to the result of converting the lexical form to a JSON
  number" (`none` when not valid or not representable, e.g. `INF`). The first argument is the
  datatype IRI. -/
  lexicalToNumber : String → String → Option JNum

/-- Parameters for the RDF algorithms (§8). -/
structure RdfParams where
  /-- §8.1: "An IRI is well-formed if it matches the ABNF for IRI as described in [RFC3987]." -/
  isWellFormedIri : String → Bool
  /-- §8.1: "A blank node identifier is well-formed if it matches the EBNF for
  BLANK_NODE_LABEL as described in [Turtle]." -/
  isWellFormedBNode : String → Bool
  /-- §8.1: "any language tag is well-formed according to section 2.2.9 of [BCP47]". -/
  isWellFormedLang : String → Bool
  /-- §8.2 step 8 / §8.6: "convert value to the canonical lexical form using the result of
  transforming the internal representation of value to JSON" (JCS [RFC8785] per the issue
  note; transcribed as `jcsCanonicalJson` in `Jcs.lean`). An error is a JCS failure, which
  RFC 8785 §3.2.2.3 requires for numbers that are not finite. -/
  canonicalJson : JValue → Except String String
  /-- §8.5 step 5: "turning the lexical value of value into the JSON-LD internal
  representation"; `none` when "not valid JSON according to the JSON Grammar [RFC8259]". -/
  parseJson : String → Option JValue
  /-- §8.6 number formatting. -/
  numFmt : NumberFormatting

end Owl2Verify.SemWeb.Full.JsonLdRdf
