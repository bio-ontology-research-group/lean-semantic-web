/-!
  Owl2Verify.SemWeb.Full.JsonLdExpand.Json

  Part 1 of the full Lean translation of JSON-LD 1.1 (W3C Recommendation 16 July 2020)
  and of the first half of JSON-LD 1.1 Processing Algorithms and API (W3C Recommendation
  16 July 2020).  This part holds:

  * the JSON-LD internal representation (API §1.4 "JSON-LD internal representation":
    arrays, maps, strings, numbers, booleans and null), with maps as ORDERED key-value
    lists;
  * the keyword list (Syntax §1.7, §9.16; API §1.4.2);
  * the lexical helpers the algorithms use (keyword form "@"1*ALPHA, gen-delim, compact IRI
    split, blank node identifier);
  * the "add value" macro (API §1.4.1);
  * the JsonLdErrorCode enumeration (API §9.6.2);
  * the parameters the documents delegate elsewhere (IRI syntax and resolution, the
    LoadDocumentCallback, BCP47 well-formedness, the processor-defined context limit,
    processing mode).

  Core Lean 4 only.  No axioms, no partial definitions.
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExpand

/-! ## Numbers

API §1.4 "number": "In the internal representation, a number is equivalent to either a long
or double, depending on if the number has a non-zero fractional part".  Modelling note: we
represent a JSON number exactly, as a decimal `mantissa × 10^exponent`; floating point is
not modelled.  Only two operations are needed by the translated sections: comparing with
1.1 (`@version`, API §4.1.2 step 5.5.1) and deciding whether the fractional part is
non-zero (Syntax §8). -/

/-- API §1.4 "number" (exact decimal representation `mantissa × 10^exponent`). -/
structure JNum where
  mantissa : Int
  exponent : Int
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A JSON integer literal. -/
def JNum.ofInt (i : Int) : JNum := ⟨i, 0⟩

/-- Numeric (not representational) equality of two decimals. -/
def JNum.numEq (a b : JNum) : Bool :=
  if a.exponent ≤ b.exponent then
    a.mantissa = b.mantissa * (10 : Int) ^ (b.exponent - a.exponent).toNat
  else
    a.mantissa * (10 : Int) ^ (a.exponent - b.exponent).toNat = b.mantissa

/-- API §4.1.2 step 5.5.1: "If the associated value is not 1.1 ..."  (numeric comparison). -/
def JNum.isOnePointOne (n : JNum) : Bool := n.numEq ⟨11, -1⟩

/-- Syntax §8: "numbers with a non-zero fractional part, i.e., the result of a modulo-1
operation".  `true` iff the number is not an integer. -/
def JNum.hasNonZeroFraction (n : JNum) : Bool :=
  if n.exponent ≥ 0 then false
  else n.mantissa % (10 : Int) ^ (-n.exponent).toNat != 0

/-! ## The JSON-LD internal representation -/

/-- API §1.4 "JSON-LD internal representation": "arrays, maps, strings, numbers, booleans,
and null".  Maps ("JSON object", API §1.4) are ordered lists of entries; Syntax §9 "keys in
objects MUST be unique" is the separate predicate `JValue.UniqueKeys`. -/
inductive JValue where
  | null
  | bool (b : Bool)
  | num (n : JNum)
  | str (s : String)
  | arr (xs : List JValue)
  | obj (kvs : List (String × JValue))
  deriving Repr, Inhabited

/-- A map (API §1.4 "JSON object" / [INFRA] map) as an ordered entry list. -/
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
/-- Pointwise equality of JSON arrays. -/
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

/-- API §1.4 "scalar": "A scalar is either a string, number, true, or false." -/
def JValue.isScalar : JValue → Bool
  | .str _ | .num _ | .bool _ => true
  | _ => false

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

/-- The string inside a string value. -/
def JValue.getStr? : JValue → Option String
  | .str s => some s
  | _ => none

/-- "Convert value into an array, if necessary" (used throughout API §5.1.2). -/
def JValue.asArray : JValue → List JValue
  | .arr xs => xs
  | v => [v]

/-! ### Map operations -/

/-- Look up the value of the entry with key `k`. -/
def JObj.get? (m : JObj) (k : String) : Option JValue :=
  match m with
  | [] => none
  | (k', v) :: rest => if k' == k then some v else JObj.get? rest k

/-- "map contains the entry k". -/
def JObj.has (m : JObj) (k : String) : Bool := (m.get? k).isSome

/-- Set the entry `k` to `v`: replace in place if present, otherwise append. -/
def JObj.set (m : JObj) (k : String) (v : JValue) : JObj :=
  if m.has k then m.map (fun e => if e.1 == k then (k, v) else e) else m ++ [(k, v)]

/-- Remove the entry `k`. -/
def JObj.erase (m : JObj) (k : String) : JObj := m.filter (fun e => e.1 != k)

/-- The keys of a map, in order. -/
def JObj.keys (m : JObj) : List String := m.map (·.1)

/-- Syntax §9: "In contrast to JSON, in JSON-LD the keys in objects MUST be unique." -/
def JObj.uniqueKeys (m : JObj) : Bool :=
  let rec go : List String → List String → Bool
    | _, [] => true
    | seen, k :: ks => !(seen.contains k) && go (k :: seen) ks
  go [] m.keys

/-- "the map contains only entries whose keys are in `ks`". -/
def JObj.keysWithin (m : JObj) (ks : List String) : Bool := m.all (fun e => ks.contains e.1)

/-! ### Lexicographic order

API §5.1.2 orders keys "lexicographically".  Modelling note: we use code-point order on the
Unicode scalar values (`Char.val`); the document does not fix the collation (JavaScript
processors compare UTF-16 code units, which differs only above the BMP). -/

/-- Strict lexicographic order on character lists (code-point order). -/
def charListLt : List Char → List Char → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a.val < b.val then true else if a.val == b.val then charListLt as bs else false

/-- Strict lexicographic order on strings. -/
def strLt (a b : String) : Bool := charListLt a.toList b.toList

/-- Insert into a list sorted by `strLt`. -/
def insertSorted {α : Type} (key : α → String) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if strLt (key x) (key y) then x :: y :: ys else y :: insertSorted key x ys

/-- Insertion sort by a string key (stable). -/
def sortBy {α : Type} (key : α → String) : List α → List α
  | [] => []
  | x :: xs => insertSorted key x (sortBy key xs)

/-- Strings ordered lexicographically. -/
def sortStrings (xs : List String) : List String := sortBy id xs

/-- Map entries ordered lexicographically by key. -/
def sortEntries (m : JObj) : JObj := sortBy (·.1) m

/-- "ordered lexicographically by key if ordered is true" (API §5.1.2 step 13). -/
def orderedIf (ordered : Bool) (m : JObj) : JObj := if ordered then sortEntries m else m

/-! ### Equality up to key order (used only to compare test results)

The JSON-LD test suite compares JSON documents as JSON, where member order is not
significant.  `JValue.normalize` sorts every map by key, recursively; array order is kept. -/

mutual
/-- Sort every map by key, recursively. -/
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

/-- JSON equality with member order ignored. -/
def JValue.eqUpToKeyOrder (a b : JValue) : Bool := a.normalize == b.normalize

/-! ## Lexical helpers on strings -/

/-- `s` contains the character `c`. -/
def strHasChar (s : String) (c : Char) : Bool := s.toList.contains c

/-- RFC 5234 ALPHA. -/
def isAlphaChar (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

/-- RFC 5234 DIGIT. -/
def isDigitChar (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- API §4.2.2 step 5, §5.2.2 step 2: "has the form of a keyword (i.e., it matches the ABNF
rule "@"1*ALPHA from [RFC5234])". -/
def hasKeywordForm (s : String) : Bool :=
  match s.toList with
  | '@' :: c :: cs => (c :: cs).all isAlphaChar
  | _ => false

/-- API §1.4 "blank node identifier": "Blank node identifiers begin with _:". -/
def isBlankNodeId (s : String) : Bool :=
  match s.toList with
  | '_' :: ':' :: _ => true
  | _ => false

/-- API §4.2.2 step 14.2.5: "an IRI ending with a gen-delim character" ([RFC3986] gen-delims
`: / ? # [ ] @`). -/
def isGenDelim (c : Char) : Bool :=
  c == ':' || c == '/' || c == '?' || c == '#' || c == '[' || c == ']' || c == '@'

/-- Last character of a string. -/
def lastChar? (s : String) : Option Char := s.toList.getLast?

/-- `s` ends with a gen-delim character. -/
def endsWithGenDelim (s : String) : Bool :=
  match lastChar? s with
  | some c => isGenDelim c
  | none => false

/-- Split a character list at the first occurrence of `c` (the separator is dropped). -/
def splitAtFirst (c : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | x :: xs =>
    if x == c then some ([], xs)
    else match splitAtFirst c xs with
      | some (p, s) => some (x :: p, s)
      | none => none

/-- API §5.2.2 step 6.1: "Split value into a prefix and suffix at the first occurrence of a
colon (:)." -/
def splitPrefix? (s : String) : Option (String × String) :=
  match splitAtFirst ':' s.toList with
  | some (p, q) => some (String.ofList p, String.ofList q)
  | none => none

/-- API §5.2.2 step 6, §4.2.2 step 15: "contains a colon (:) anywhere after the first
character". -/
def hasColonAfterFirst (s : String) : Bool :=
  match s.toList with
  | [] => false
  | _ :: cs => cs.contains ':'

/-- API §4.2.2 step 14.2.4: "contains a colon (:) anywhere but as the first or last
character". -/
def hasInnerColon (s : String) : Bool :=
  match s.toList with
  | [] => false
  | _ :: cs => (cs.dropLast).contains ':'

/-- Prefix test on strings. -/
def strStartsWith (s p : String) : Bool := p.toList.isPrefixOf s.toList

/-! ## Keywords

Syntax §1.7 (non-normative list), normative §9.16; API §1.4.2 adds `@preserve`.  The
Expansion Algorithm (API §5.1.2 step 13.4.15) also treats the framing keywords `@default`,
`@embed`, `@explicit`, `@omitDefault` and `@requireAll` as keywords.  Modelling note: the
document has no single list; we take the union (see the coverage file, Observations). -/

/-- Syntax §1.7 / §9.16: the 23 keywords of JSON-LD 1.1 syntax. -/
def syntaxKeywords : List String :=
  ["@base", "@container", "@context", "@direction", "@graph", "@id", "@import", "@included",
   "@index", "@json", "@language", "@list", "@nest", "@none", "@prefix", "@propagate",
   "@protected", "@reverse", "@set", "@type", "@value", "@version", "@vocab"]

/-- API §5.1.2 step 13.4.15: "any other framing keyword (@default, @embed, @explicit,
@omitDefault, or @requireAll)"; API §1.4.2: `@preserve`. -/
def framingKeywords : List String :=
  ["@default", "@embed", "@explicit", "@omitDefault", "@requireAll", "@preserve"]

/-- API §1.4 "keyword". -/
def isKeyword (s : String) : Bool := syntaxKeywords.contains s || framingKeywords.contains s

/-! ## The "add value" macro (API §1.4.1) -/

/-- API §1.4.1 "add value", for a single non-array value (steps 1 and 3). -/
def addValueOne (object : JObj) (key : String) (value : JValue) (asArray : Bool) : JObj :=
  -- step 1: "If as array is true and the value of key in object does not exist or is not
  -- an array, set it to a new array containing any original value."
  let object :=
    if asArray then
      match object.get? key with
      | none => object.set key (.arr [])
      | some (.arr _) => object
      | some orig => object.set key (.arr [orig])
    else object
  -- step 3.1: "If key is not an entry in object, add value as the value of key in object."
  match object.get? key with
  | none => object.set key value
  -- step 3.2: append, turning a non-array into an array first
  | some (.arr xs) => object.set key (.arr (xs ++ [value]))
  | some orig => object.set key (.arr [orig, value])

/-- API §1.4.1 "add value": "Used as a macro within various algorithms as a way to add a value
to an entry in a map (object) using a specified key.  The invocation may include an as array
flag defaulting to false."  Step 2: "If value is an array, then for each element v in value,
use add value recursively". -/
def addValue (object : JObj) (key : String) (value : JValue) (asArray : Bool := false) : JObj :=
  match value with
  | .arr vs =>
    -- step 1 still applies when the array is empty
    let object :=
      if asArray then
        match object.get? key with
        | none => object.set key (.arr [])
        | some (.arr _) => object
        | some orig => object.set key (.arr [orig])
      else object
    vs.foldl (fun o v => addValueOne o key v asArray) object
  | v => addValueOne object key v asArray

/-! ## Errors (API §9.6) -/

/-- API §9.6.2 `JsonLdErrorCode`: every code of the enumeration, in document order. -/
inductive JsonLdErrorCode where
  | collidingKeywords | conflictingIndexes | contextOverflow | cyclicIRIMapping
  | invalidIdValue | invalidImportValue | invalidIncludedValue | invalidIndexValue
  | invalidNestValue | invalidPrefixValue | invalidPropagateValue | invalidProtectedValue
  | invalidReverseValue | invalidVersionValue | invalidBaseDirection | invalidBaseIRI
  | invalidContainerMapping | invalidContextEntry | invalidContextNullification
  | invalidDefaultLanguage | invalidIRIMapping | invalidJSONLiteral | invalidKeywordAlias
  | invalidLanguageMapValue | invalidLanguageMapping | invalidLanguageTaggedString
  | invalidLanguageTaggedValue | invalidLocalContext | invalidRemoteContext
  | invalidReversePropertyMap | invalidReversePropertyValue | invalidReverseProperty
  | invalidScopedContext | invalidScriptElement | invalidSetOrListObject
  | invalidTermDefinition | invalidTypeMapping | invalidTypeValue | invalidTypedValue
  | invalidValueObjectValue | invalidValueObject | invalidVocabMapping
  | iriConfusedWithPrefix | keywordRedefinition | loadingDocumentFailed
  | loadingRemoteContextFailed | multipleContextLinkHeaders | processingModeConflict
  | protectedTermRedefinition
  deriving Repr, BEq, DecidableEq, Inhabited

/-- API §9.6.2: the string value of each `JsonLdErrorCode` member of the WebIDL enumeration
(`enum JsonLdErrorCode { "colliding keywords", ... }`). -/
def JsonLdErrorCode.name : JsonLdErrorCode → String
  | .collidingKeywords => "colliding keywords"
  | .conflictingIndexes => "conflicting indexes"
  | .contextOverflow => "context overflow"
  | .cyclicIRIMapping => "cyclic IRI mapping"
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
  | .invalidBaseIRI => "invalid base IRI"
  | .invalidContainerMapping => "invalid container mapping"
  | .invalidContextEntry => "invalid context entry"
  | .invalidContextNullification => "invalid context nullification"
  | .invalidDefaultLanguage => "invalid default language"
  | .invalidIRIMapping => "invalid IRI mapping"
  | .invalidJSONLiteral => "invalid JSON literal"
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

/-- All 49 codes, in the order of API §9.6.2. -/
def JsonLdErrorCode.all : List JsonLdErrorCode :=
  [.collidingKeywords, .conflictingIndexes, .contextOverflow, .cyclicIRIMapping, .invalidIdValue, .invalidImportValue, .invalidIncludedValue, .invalidIndexValue, .invalidNestValue, .invalidPrefixValue, .invalidPropagateValue, .invalidProtectedValue, .invalidReverseValue, .invalidVersionValue, .invalidBaseDirection, .invalidBaseIRI, .invalidContainerMapping, .invalidContextEntry, .invalidContextNullification, .invalidDefaultLanguage, .invalidIRIMapping, .invalidJSONLiteral, .invalidKeywordAlias, .invalidLanguageMapValue, .invalidLanguageMapping, .invalidLanguageTaggedString, .invalidLanguageTaggedValue, .invalidLocalContext, .invalidRemoteContext, .invalidReversePropertyMap, .invalidReversePropertyValue, .invalidReverseProperty, .invalidScopedContext, .invalidScriptElement, .invalidSetOrListObject, .invalidTermDefinition, .invalidTypeMapping, .invalidTypeValue, .invalidTypedValue, .invalidValueObjectValue, .invalidValueObject, .invalidVocabMapping, .iriConfusedWithPrefix, .keywordRedefinition, .loadingDocumentFailed, .loadingRemoteContextFailed, .multipleContextLinkHeaders, .processingModeConflict, .protectedTermRedefinition]

/-- The outcome of an aborted run: a JSON-LD error ("an ... error has been detected and
processing is aborted"), or exhaustion of the recursion fuel (modelling artefact). -/
inductive Err where
  | code (c : JsonLdErrorCode)
  | outOfFuel
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The result monad of every algorithm. -/
abbrev M := Except Err

/-- "an X error has been detected and processing is aborted". -/
def abort {α : Type} (c : JsonLdErrorCode) : M α := .error (.code c)

/-! ## Parameters delegated to other specifications -/

/-- API §9.4 `RemoteDocument` (only the fields the translated algorithms read). -/
structure RemoteDocument where
  /-- "documentUrl": the final URL of the loaded document. -/
  documentUrl : String
  /-- "document": the retrieved document in the internal representation. -/
  document : JValue
  /-- "contextUrl": a context IRI from an HTTP Link header, if any. -/
  contextUrl : Option String := none

/-- API §1.4 "processing mode": json-ld-1.0 or json-ld-1.1. -/
inductive ProcessingMode where
  | jsonLd10
  | jsonLd11
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Everything the documents delegate to other specifications, as explicit parameters.

* `isIRI`: "has the form of an IRI" / "is an IRI" (API §1.4: "The absolute form of an IRI",
  [RFC3987]);
* `isIRIReference`: [RFC3987] IRI reference (absolute or relative);
* `resolve ref base`: "the result of resolving ref against base" ([RFC3986] §5.2, with the
  [RFC3987] §6.5 extension; API §5.2.2 step 8);
* `loadDocument`: the LoadDocumentCallback (API §9.4), `none` meaning "cannot be
  dereferenced".  Modelling note: the callback is a pure function, so step 5.2.4 of API §4.1.2
  ("If context was previously dereferenced ... MUST NOT do a further dereference") is
  satisfied without a cache: a second dereference returns the same document;
* `isWellFormedLanguageTag`: [BCP47] §2.2.9 well-formedness (only used for warnings in the
  algorithms and for the grammar);
* `maxRemoteContexts`: "a processor defined limit" (API §4.1.2 step 5.2.3);
* `processingMode`: the processingMode API option (API §9.3). -/
structure Env where
  isIRI : String → Bool
  isIRIReference : String → Bool
  resolve : String → String → String
  loadDocument : String → Option RemoteDocument
  isWellFormedLanguageTag : String → Bool
  maxRemoteContexts : Nat
  processingMode : ProcessingMode := .jsonLd11
  /-- Reading switch for API §4.1.2 step 5.2.3 "otherwise, add context to remote contexts"
  (see the coverage file, Observations).  `false` (the literal reading, default): the
  addition persists for the remaining items of the same local-context array, so a later
  `@base` in that array is ignored by step 5.7.  `true`: the addition is visible only to the
  recursive call of step 5.2.6. -/
  remoteContextsPerItem : Bool := false

/-- Properties the documents assume of the delegated functions (stated, not used by the
algorithms): every IRI is an IRI reference, and an IRI resolves to itself. -/
structure Env.Laws (env : Env) : Prop where
  iri_is_reference : ∀ s, env.isIRI s = true → env.isIRIReference s = true
  resolve_absolute : ∀ r b, env.isIRI r = true → env.resolve r b = r
  resolve_gives_iri : ∀ r b, env.isIRI b = true → env.isIRIReference r = true →
    env.isIRI (env.resolve r b) = true

/-- "processing mode is json-ld-1.0". -/
def Env.is10 (env : Env) : Bool := env.processingMode == .jsonLd10

/-! ## Structural facts -/

theorem hasKeywordForm_at : hasKeywordForm "@" = false := by decide
theorem hasKeywordForm_ignoreMe : hasKeywordForm "@ignoreMe" = true := by decide
theorem hasKeywordForm_dot : hasKeywordForm "@foo.bar" = false := by decide
theorem isKeyword_type : isKeyword "@type" = true := by decide
theorem syntaxKeywords_length : syntaxKeywords.length = 23 := by decide
/-- API §9.6.2 lists 49 distinct error codes. -/
theorem errorCodes_count : JsonLdErrorCode.all.length = 49 ∧
    (JsonLdErrorCode.all.map JsonLdErrorCode.name).length = 49 := by decide
theorem syntaxKeywords_have_form : syntaxKeywords.all hasKeywordForm = true := by decide
theorem oneOne : JNum.isOnePointOne ⟨110, -2⟩ = true := by decide
theorem oneOne' : JNum.isOnePointOne ⟨1, 0⟩ = false := by decide

/-- add value, as-array, on a missing key gives a singleton array. -/
theorem addValue_new :
    (JValue.obj (addValue [] "p" (.str "v") true) == .obj [("p", .arr [.str "v"])]) = true := by
  decide

/-- add value without as-array keeps a single value unwrapped, and a second value makes an
array (API §1.4.1 steps 3.1, 3.2). -/
theorem addValue_twice :
    (JValue.obj (addValue (addValue [] "p" (.str "a")) "p" (.str "b")) ==
      .obj [("p", .arr [.str "a", .str "b"])]) = true := by
  decide

/-- add value with an empty array and as-array creates an empty array entry (step 1). -/
theorem addValue_empty :
    (JValue.obj (addValue [] "p" (.arr []) true) == .obj [("p", .arr [])]) = true := by decide

end Owl2Verify.SemWeb.Full.JsonLdExpand
