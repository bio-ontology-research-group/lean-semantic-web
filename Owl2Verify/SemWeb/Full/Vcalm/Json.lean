/-!
# VCALM v1.0: basic definitions (JSON values, the OpenAPI schema subset, string grammars)

Local definitions only.  No other `SemWeb.Full` module is imported; the JSON value type and the
string utilities below are copied (with small changes) from
`Owl2Verify/SemWeb/Full/VcDataIntegrity/Basic.lean`, as the coverage file says.

* `Json`: JSON values (RFC 8259); every request and response body of the API is one
  (section 2.4 "Content Serialization": "MUST be serialized as JSON").
* `Schema`: the fragment of OpenAPI / JSON Schema that the endpoint tables of the specification
  use ("an object of the following form", "Each item in the ... array MUST be a string",
  "Either ... or ...", "This MUST be EnvelopedVerifiableCredential"), with a validator.
* small grammars the document uses in its prose: `urn:uuid` values (3.6, 3.6.6), JSON pointers
  (RFC 6901, used by `result` and `createAuthorizationRequest` in 3.6.1), `data:` URLs (prefix
  only; RFC 2397 itself is a parameter), RFC 3986 `path-absolute` (OAuth 2.0 scope syntax).
-/

namespace Owl2Verify.SemWeb.Full.Vcalm

/-- JSON values (RFC 8259).  Objects are association lists (order kept).  Numbers are integers
only (modelling note: every number in the document's API tables and examples is an integer). -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Repr, Inhabited

/-- First value of key `k` in an association list. -/
def lookupKV {β : Type} : List (String × β) → String → Option β
  | [], _ => none
  | (k', v) :: r, k => if k' == k then some v else lookupKV r k

namespace Json

/-- First value stored under key `k` of an object. -/
def get? : Json → String → Option Json
  | .obj kvs, k => lookupKV kvs k
  | _, _ => none

def has (j : Json) (k : String) : Bool := (j.get? k).isSome

def isObj : Json → Bool | .obj _ => true | _ => false
def isStr : Json → Bool | .str _ => true | _ => false
def isArr : Json → Bool | .arr _ => true | _ => false
def isBool : Json → Bool | .bool _ => true | _ => false

def asStr? : Json → Option String | .str s => some s | _ => none
def asArr? : Json → Option (List Json) | .arr xs => some xs | _ => none
def asBool? : Json → Option Bool | .bool b => some b | _ => none
def asObj? : Json → Option (List (String × Json)) | .obj kvs => some kvs | _ => none

/-- String value of key `k`, if it is a string. -/
def str? (j : Json) (k : String) : Option String := (j.get? k).bind asStr?

/-- Boolean value of key `k`, if it is a boolean. -/
def bool? (j : Json) (k : String) : Option Bool := (j.get? k).bind asBool?

def keys : Json → List String
  | .obj kvs => kvs.map (·.1)
  | _ => []

/-- The "one or more" view of a value: an array is its items, anything else a singleton. -/
def items : Json → List Json
  | .arr xs => xs
  | j => [j]

/-- The empty JSON object `{}`. -/
def empty : Json := .obj []

/-- Set the value of key `k`: replace the first entry with key `k`, or append one. -/
def set (j : Json) (k : String) (v : Json) : Json :=
  match j with
  | .obj kvs =>
    if kvs.any (fun p => p.1 == k) then
      .obj (kvs.map (fun p => if p.1 == k then (k, v) else p))
    else .obj (kvs ++ [(k, v)])
  | _ => j

/-- Remove key `k`. -/
def del (j : Json) (k : String) : Json :=
  match j with
  | .obj kvs => .obj (kvs.filter (fun p => !(p.1 == k)))
  | _ => j

/-- Structural equality bounded by `fuel` (object members compared in any order). -/
def eqU : Nat → Json → Json → Bool
  | 0, _, _ => false
  | _ + 1, .null, .null => true
  | _ + 1, .bool a, .bool b => a == b
  | _ + 1, .num a, .num b => a == b
  | _ + 1, .str a, .str b => a == b
  | n + 1, .arr xs, .arr ys =>
    xs.length == ys.length && (xs.zip ys).all (fun p => eqU n p.1 p.2)
  | n + 1, .obj xs, .obj ys =>
    xs.length == ys.length &&
      xs.all (fun p => ys.any (fun q => p.1 == q.1 && eqU n p.2 q.2))
  | _, _, _ => false

instance : BEq Json := ⟨eqU 64⟩

end Json

/-! ## String utilities (on `String.toList`, so that `decide +kernel` can evaluate them) -/

def startsWith (s p : String) : Bool := p.toList.isPrefixOf s.toList

def isDig (c : Char) : Bool := Nat.ble 48 c.toNat && Nat.ble c.toNat 57
def isAlphaC (c : Char) : Bool :=
  (Nat.ble 65 c.toNat && Nat.ble c.toNat 90) || (Nat.ble 97 c.toNat && Nat.ble c.toNat 122)
def isAlnumC (c : Char) : Bool := isDig c || isAlphaC c
def isHexC (c : Char) : Bool :=
  isDig c || (Nat.ble 97 c.toNat && Nat.ble c.toNat 102) || (Nat.ble 65 c.toNat && Nat.ble c.toNat 70)

/-- Split a character list at every occurrence of `c`. -/
def splitL (c : Char) : List Char → List (List Char)
  | [] => [[]]
  | x :: xs =>
    if x = c then [] :: splitL c xs
    else match splitL c xs with
      | [] => [[x]]
      | y :: ys => (x :: y) :: ys

/-- Split a string at every occurrence of `c`. -/
def splitS (c : Char) (s : String) : List String := (splitL c s.toList).map String.ofList

/-- Split at the first occurrence of `c`: the part before and (if `c` occurs) the part after. -/
def splitFirst (c : Char) : List Char → List Char × Option (List Char)
  | [] => ([], none)
  | x :: xs =>
    if x = c then ([], some xs)
    else let r := splitFirst c xs; (x :: r.1, r.2)

/-! ## `urn:uuid` values (3.6 "The value SHOULD be a urn:uuid value") -/

/-- `n` hexadecimal digits. -/
def hexRun (n : Nat) (l : List Char) : Bool := l.length == n && l.all isHexC

/-- The UUID string representation of RFC 9562 (8-4-4-4-12 hexadecimal digits). -/
def isUuid (s : String) : Bool :=
  match splitL '-' s.toList with
  | [a, b, c, d, e] => hexRun 8 a && hexRun 4 b && hexRun 4 c && hexRun 4 d && hexRun 12 e
  | _ => false

/-- A `urn:uuid:` URN (RFC 9562 section 4). -/
def isUrnUuid (s : String) : Bool :=
  startsWith s "urn:uuid:" && isUuid (String.ofList (s.toList.drop 9))

/-! ## JSON pointers (RFC 6901), used by 3.6.1 `result` and `createAuthorizationRequest` -/

/-- A reference token: `~` only as `~0` or `~1`. -/
def refTokenOk : List Char → Bool
  | [] => true
  | '~' :: '0' :: r => refTokenOk r
  | '~' :: '1' :: r => refTokenOk r
  | '~' :: _ => false
  | _ :: r => refTokenOk r

/-- Unescape a reference token (`~1` to `/` first, then `~0` to `~`, RFC 6901 section 4). -/
def unescapeTok : List Char → List Char
  | [] => []
  | '~' :: '1' :: r => '/' :: unescapeTok r
  | '~' :: '0' :: r => '~' :: unescapeTok r
  | c :: r => c :: unescapeTok r

/-- `json-pointer = *( "/" reference-token )`. -/
def isJsonPointer (s : String) : Bool :=
  match s.toList with
  | [] => true
  | '/' :: r => (splitL '/' r).all refTokenOk
  | _ => false

/-- Reference tokens of a pointer (unescaped). -/
def pointerTokens (s : String) : List String :=
  match s.toList with
  | '/' :: r => (splitL '/' r).map (fun t => String.ofList (unescapeTok t))
  | _ => []

/-- Array index token: `0` or a digit string without leading zero. -/
def indexTok? (t : String) : Option Nat :=
  match t.toList with
  | ['0'] => some 0
  | c :: r => if c != '0' && (c :: r).all isDig then
      some ((c :: r).foldl (fun a d => a * 10 + (d.toNat - 48)) 0) else none
  | [] => none

/-- Evaluate a JSON pointer against a document (RFC 6901 section 4). -/
def resolveTokens : List String → Json → Option Json
  | [], j => some j
  | t :: ts, .obj kvs => (lookupKV kvs t).bind (resolveTokens ts)
  | t :: ts, .arr xs => (indexTok? t).bind (fun i => xs[i]?.bind (resolveTokens ts))
  | _ :: _, _ => none

def resolvePointer (doc : Json) (p : String) : Option Json :=
  if isJsonPointer p then resolveTokens (pointerTokens p) doc else none

/-- 3.6.1: a variable reference is "either the name of a top-level variable in the exchange's
variables object ... or a JSON pointer to any variable within the exchange's variables object".
Modelling choice: a value that begins with `/` (or is empty) is read as a pointer, anything
else as a top-level name (the text does not say how to tell the two apart; Observation). -/
def resolveVarRef (vars : Json) (ref : String) : Option Json :=
  if ref.toList.head? == some '/' || ref.isEmpty then resolvePointer vars ref
  else vars.get? ref

/-! ## RFC 3986 `path-absolute` (for the OAuth 2.0 scope syntax of 2.4) -/

/-- `unreserved / sub-delims / ":" / "@"` (single characters of `pchar`). -/
def pcharSingle (c : Char) : Bool :=
  isAlnumC c || "-._~!$&'()*+,;=:@".toList.contains c

/-- A segment: `*pchar`, with `pct-encoded = "%" HEXDIG HEXDIG`. -/
def segmentOk : List Char → Bool
  | [] => true
  | '%' :: a :: b :: r => isHexC a && isHexC b && segmentOk r
  | '%' :: _ => false
  | c :: r => pcharSingle c && segmentOk r

/-- `path-absolute = "/" [ segment-nz *( "/" segment ) ]`. -/
def isPathAbsolute (s : String) : Bool :=
  match s.toList with
  | '/' :: r =>
    match splitL '/' r with
    | [] => true
    | first :: rest =>
      if first.isEmpty then rest.isEmpty  -- only "/" itself; "//..." is not path-absolute
      else segmentOk first && rest.all segmentOk
  | _ => false

/-! ## The OpenAPI / JSON Schema subset used by the endpoint tables -/

/-- Schemas as the specification's endpoint tables state them.  Object schemas do not forbid
extra members (OpenAPI default `additionalProperties: true`); section 2.4 "Options" makes
unknown options an error separately (`Architecture.optionsHandled`). -/
inductive Schema where
  /-- any JSON value -/
  | any
  /-- "an object" (no further constraint) -/
  | anyObj
  /-- the empty object `{}` ("An object empty of exchange continuation properties") -/
  | emptyObj
  | str
  | bool
  | int
  /-- "The value MUST be `s`" -/
  | constStr (s : String)
  /-- a string that "MUST be a "data:" scheme URL [RFC2397]" (prefix test; see `dataUrlOk`) -/
  | dataUrl
  /-- an array whose items all satisfy the schema -/
  | arr (items : Schema)
  /-- an object: member schemas and the list of required members -/
  | obj (props : List (String × Schema)) (required : List String)
  /-- "Either ... or ...": exactly one alternative matches (OpenAPI `oneOf`) -/
  | oneOf (alts : List Schema)
  /-- "One of" read inclusively (OpenAPI `anyOf`) -/
  | anyOf (alts : List Schema)
  deriving Inhabited

/-- 2.4 / RFC 2397: the `data:` URL test used in the schemas.  Modelling note: only the scheme
prefix is checked; the RFC 2397 grammar (media type, `;base64`, `,` data) is delegated. -/
def dataUrlOk (s : String) : Bool := startsWith s "data:"

/-- Validation of a value against a schema, bounded by `fuel` (the nesting depth of the
schema; every schema of the document has depth below 16, and the checks use fuel 32). -/
def Schema.valid : Nat → Schema → Json → Bool
  | 0, _, _ => false
  | _ + 1, .any, _ => true
  | _ + 1, .anyObj, j => j.isObj
  | _ + 1, .emptyObj, .obj kvs => kvs.isEmpty
  | _ + 1, .str, j => j.isStr
  | _ + 1, .bool, j => j.isBool
  | _ + 1, .int, .num _ => true
  | _ + 1, .constStr s, .str t => s == t
  | _ + 1, .dataUrl, .str t => dataUrlOk t
  | n + 1, .arr s, .arr xs => xs.all (fun x => Schema.valid n s x)
  | n + 1, .obj ps req, .obj kvs =>
    req.all (fun k => kvs.any (fun p => p.1 == k)) &&
      ps.all (fun p => match lookupKV kvs p.1 with
        | some v => Schema.valid n p.2 v
        | none => true)
  | n + 1, .oneOf alts, j => (alts.filter (fun s => Schema.valid n s j)).length == 1
  | n + 1, .anyOf alts, j => alts.any (fun s => Schema.valid n s j)
  | _, _, _ => false

/-- Validation with the fuel used throughout. -/
def Schema.ok (s : Schema) (j : Json) : Bool := Schema.valid 32 s j

/-! ## Basic checks -/

example : isUrnUuid "urn:uuid:cdc77118-6bfa-11ec-aceb-10bf48838a41" = true := by decide +kernel
example : isUrnUuid "417bcaf2-14d9-11f0-99d7-9f094678517b" = false := by decide +kernel
example : isJsonPointer "/a~1b/0" = true := by decide +kernel
example : isJsonPointer "a/b" = false := by decide +kernel
example : isPathAbsolute "/" = true := by decide +kernel
example : isPathAbsolute "/credentials/issue" = true := by decide +kernel
example : isPathAbsolute "//x" = false := by decide +kernel
example : isPathAbsolute "exchanges" = false := by decide +kernel

/-- RFC 6901 section 5 style check on a small document. -/
example :
    resolvePointer (.obj [("results", .obj [("verify", .obj [("did", .str "did:example:1")])])])
      "/results/verify/did" == some (.str "did:example:1") := by decide +kernel

end Owl2Verify.SemWeb.Full.Vcalm
