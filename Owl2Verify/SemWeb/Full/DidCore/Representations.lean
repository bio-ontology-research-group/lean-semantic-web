import Owl2Verify.SemWeb.Full.DidCore.Properties
/-!
# DID Core v1.0, Section 6: representations

* `Json` : JSON values (RFC 8259).  A number is `num mant frac`, the decimal `mant / 10^frac`
  written with `frac` fractional digits; `frac = 0` is "a JSON Number without a decimal or
  fractional component".  Exponent notation is not modelled (simplified: Observation 10).
* 6.2.1 production table: `produceJ`; 6.2.2 consumption table: `consumeJ`, guided by a type
  hint (`Hint`) that stands for "where the data model entry value is a list / set /
  datetime / double / unknown".  `docHint` gives the hints for the core properties.
* 6.1 the general producer / consumer obligations, 6.2 and 6.3 the JSON and JSON-LD
  producers and consumers (`produceJson`, `produceJsonLd`, `consumeJson`, `consumeJsonLd`),
  with the representation-specific entries map (`Rse`).
* `print` : JSON text (RFC 8259) of a value, the "byte stream" of `resolveRepresentation`
  (characters rather than UTF-8 bytes: simplified).  Parsing JSON text is a parameter.
-/

namespace Owl2Verify.SemWeb.Full.DidCore

/-! ## JSON -/

inductive Json where
  | obj : List (String × Json) → Json
  | arr : List Json → Json
  | str : String → Json
  | num : Int → Nat → Json
  | bool : Bool → Json
  | null : Json
  deriving Repr, Inhabited

mutual
def Json.beq : Json → Json → Bool
  | .obj a, .obj b => Json.beqObj a b
  | .arr a, .arr b => Json.beqArr a b
  | .str a, .str b => a == b
  | .num a f, .num b g => a == b && f == g
  | .bool a, .bool b => a == b
  | .null, .null => true
  | _, _ => false
def Json.beqObj : List (String × Json) → List (String × Json) → Bool
  | [], [] => true
  | (k, v) :: a, (k', v') :: b => k == k' && Json.beq v v' && Json.beqObj a b
  | _, _ => false
def Json.beqArr : List Json → List Json → Bool
  | [], [] => true
  | v :: a, v' :: b => Json.beq v v' && Json.beqArr a b
  | _, _ => false
end

instance : BEq Json := ⟨Json.beq⟩

def Json.get? : Json → String → Option Json
  | .obj kvs, k => (kvs.find? (fun p => p.1 == k)).map (·.2)
  | _, _ => none

/-! ## 6.2.1 Production -/

mutual
/-- 6.2.1 JSON production table: map → JSON Object; list → JSON Array "serialized, in
order"; set → JSON Array "added, in order"; datetime → JSON String "serialized as an XML
Datetime normalized to UTC 00:00:00 and without sub-second decimal precision"; string → JSON
String; integer → JSON Number "without a decimal or fractional component"; double → JSON
Number "with a decimal and fractional component"; boolean → JSON Boolean; null → JSON null
literal. -/
def produceJ : Value → Json
  | .map kvs => .obj (produceMap kvs)
  | .list vs => .arr (produceList vs)
  | .set vs => .arr (produceList vs)
  | .datetime t => .str (String.ofList (printUtc t))
  | .string s => .str s
  | .integer i => .num i 0
  | .double d => if d.scale = 0 then .num (d.mant * 10) 1 else .num d.mant d.scale
  | .boolean b => .bool b
  | .null => .null
def produceMap : List (String × Value) → List (String × Json)
  | [] => []
  | (k, v) :: r => (k, produceJ v) :: produceMap r
def produceList : List Value → List Json
  | [] => []
  | v :: r => produceJ v :: produceList r
end

/-! ## 6.2.2 Consumption -/

/-- What the data model expects for an entry value ("where the data model entry value is a
list or unknown / a set / a datetime / string or unknown / a double"). -/
inductive Hint where
  | unknown
  | string
  | datetime
  | double
  | list (h : Hint)
  | set (h : Hint)
  | map (fields : List (String × Hint))
  deriving Repr, Inhabited

/-- The hint for entry `k` of a map. -/
def Hint.field : Hint → String → Hint
  | .map fs, k => match fs.find? (fun p => p.1 == k) with
    | some (_, h) => h
    | none => .unknown
  | _, _ => .unknown

/-- Errors of consumption (6.1, 6.2.2). -/
inductive ConsumeError where
  /-- Section 4 map: "with no key appearing twice" (a JSON object with a repeated member
  name; modelling choice, Observation 11) -/
  | duplicateKey
  /-- Section 4 set: "does not contain the same item twice" -/
  | duplicateSetItem
  /-- a JSON String where the entry value is a datetime but that is not an XML dateTime -/
  | badDatetime
  /-- 6.2.2 "consuming a DID document with a root element that is not a JSON Object MUST
  report an error" -/
  | rootNotObject
  /-- 6.1 "A conforming consumer MUST determine the representation of a DID document using
  the Media Type input string" (unknown media type) -/
  | unknownMediaType
  /-- 6.1 "A conforming consumer MUST produce errors when consuming non-conforming DIDs or DID
  documents" -/
  | nonConforming (vs : List Violation)
  /-- the byte stream is not JSON text (RFC 8259; parsing is a parameter) -/
  | notJson
  deriving Repr

mutual
/-- 6.2.2 JSON consumption table. -/
def consumeJ (h : Hint) : Json → Except ConsumeError Value
  | .obj kvs =>
    if noDupBy (· == ·) (kvs.map (·.1)) then
      match consumeMap h kvs with
      | .ok es => .ok (.map es)
      | .error e => .error e
    else .error .duplicateKey
  | .arr js =>
    match h with
    | .set h' =>
      match consumeList h' js with
      | .ok vs => if noDupBy Value.beq vs then .ok (.set vs) else .error .duplicateSetItem
      | .error e => .error e
    | .list h' =>
      match consumeList h' js with
      | .ok vs => .ok (.list vs)
      | .error e => .error e
    | _ =>
      match consumeList .unknown js with
      | .ok vs => .ok (.list vs)
      | .error e => .error e
  | .str s =>
    match h with
    | .datetime =>
      match parseDateTime s.toList with
      | some t => .ok (.datetime t)
      | none => .error .badDatetime
    | _ => .ok (.string s)
  | .num m f =>
    match h with
    | .double => .ok (.double ⟨m, f⟩)
    | _ => if f = 0 then .ok (.integer m) else .ok (.double ⟨m, f⟩)
  | .bool b => .ok (.boolean b)
  | .null => .ok .null
def consumeMap (h : Hint) : List (String × Json) → Except ConsumeError (List (String × Value))
  | [] => .ok []
  | (k, j) :: r =>
    match consumeJ (h.field k) j, consumeMap h r with
    | .ok v, .ok vs => .ok ((k, v) :: vs)
    | .error e, _ => .error e
    | _, .error e => .error e
def consumeList (h : Hint) : List Json → Except ConsumeError (List Value)
  | [] => .ok []
  | j :: r =>
    match consumeJ h j, consumeList h r with
    | .ok v, .ok vs => .ok (v :: vs)
    | .error e, _ => .error e
    | _, .error e => .error e
end

/-! ## Hints for the core properties (Section 5 tables, 7.1.3) -/

/-- Verification method map (Section 5, "Verification Method properties"). -/
def vmHint : Hint := .map [("id", .string), ("controller", .string), ("type", .string),
  ("publicKeyJwk", .map []), ("publicKeyMultibase", .string)]

/-- Service map (Section 5, "Service properties"). -/
def serviceHint : Hint := .map [("id", .string), ("type", .set .string),
  ("serviceEndpoint", .set .unknown)]

/-- DID document (Section 5, "DID Document properties"); the representation-specific entry
`@context` is a list (6.3). -/
def docHint : Hint := .map ([("id", .string), ("alsoKnownAs", .set .string),
  ("controller", .set .string), ("verificationMethod", .set vmHint),
  ("service", .set serviceHint), ("@context", .list .unknown)] ++
  coreRelationships.map (fun r => (r, .set vmHint)))

/-! ## 6.1 Representations, producers and consumers -/

/-- The representation-specific entries map (6.1). -/
abbrev Rse := List (String × Value)

def mtJson : String := "application/did+json"
def mtJsonLd : String := "application/did+ld+json"

/-- 6.3 / Appendix E.2 / the DID v1 context URL. -/
def didV1Context : String := "https://www.w3.org/ns/did/v1"

/-- "A list of all known representation-specific entries is available in the DID
Specification Registries" (6.1); this document defines `@context` (6.3). -/
def knownRseKeys : List String := ["@context"]

/-- 6.2.1 "All entries of a DID document MUST be included in the root JSON Object": the
representation-specific entries first, then the document entries. -/
def rootObject (doc : Value) (rse : Rse) : Json :=
  .obj (produceMap (rse ++ doc.entries))

/-- 6.1 / 6.2.1 the JSON producer: takes "a DID document data model and a
representation-specific entries map as input", returns the serialization and "the Media Type
string associated with the representation".  It refuses non-conforming documents ("MUST NOT
produce non-conforming DIDs or DID documents"). -/
def produceJson (P : Params) (doc : Value) (rse : Rse) : Except ConsumeError (Json × String) :=
  match checkDocument P doc with
  | [] => .ok (rootObject doc rse, mtJson)
  | vs => .error (.nonConforming vs)

/-- 6.3.1 "The serialized value of @context MUST be the JSON String
https://www.w3.org/ns/did/v1, or a JSON Array where the first item is the JSON String
https://www.w3.org/ns/did/v1 and the subsequent items are serialized according to the JSON
representation production rules." -/
def contextOk : Json → Bool
  | .str s => s == didV1Context
  | .arr (.str s :: _) => s == didV1Context
  | _ => false

/-- 6.3 "The JSON-LD Context is either a string or a list containing any combination of
strings and/or ordered maps." -/
def contextValueOk : Value → Bool
  | .string _ => true
  | .list vs => vs.all (fun v => v.isString || v.isMap)
  | _ => false

/-- 6.3.1 the JSON-LD producer: JSON production plus the `@context` entry ("JSON-LD
production MUST include the representation-specific @context entry").  Modelling choice: a
missing `@context` is supplied as the DID v1 context string; an `@context` whose serialized
value is not allowed by 6.3.1 is refused. -/
def produceJsonLd (P : Params) (doc : Value) (rse : Rse) : Except ConsumeError (Json × String) :=
  let rse' := if rse.any (·.1 == "@context") then rse else ("@context", .string didV1Context) :: rse
  match checkDocument P doc with
  | [] =>
    let j := rootObject doc rse'
    match j.get? "@context" with
    | some c => if contextOk c then .ok (j, mtJsonLd) else .error (.nonConforming [])
    | none => .error (.nonConforming [])
  | vs => .error (.nonConforming vs)

/-- 6.1 "A conforming consumer MUST detect any representation-specific entry across all known
representations and place the entry into a representation-specific entries map ... MUST add
all non-representation-specific entries ... to the DID document data model", then reject
non-conforming documents. -/
def splitRoot (P : Params) (m : Value) : Except ConsumeError (Value × Rse) :=
  let rse := m.entries.filter (fun p => knownRseKeys.contains p.1)
  let doc := Value.map (m.entries.filter (fun p => !knownRseKeys.contains p.1))
  match checkDocument P doc with
  | [] => .ok (doc, rse)
  | vs => .error (.nonConforming vs)

/-- 6.2.2 the JSON consumer on a parsed root element: "the root element MUST be a JSON Object
where all members of the object are entries of the DID document". -/
def consumeJson (P : Params) (j : Json) : Except ConsumeError (Value × Rse) :=
  match j with
  | .obj _ =>
    match consumeJ docHint j with
    | .ok m => splitRoot P m
    | .error e => .error e
  | _ => .error .rootNotObject

/-- The terms a JSON-LD context defines (a parameter: the content of the context documents).
The default lists the terms of the DID v1 context (https://www.w3.org/ns/did/v1) and of the
five security suite contexts the examples use (https://w3id.org/security/suites/X/v1 for X =
ed25519-2020, jws-2020, ed25519-2018, x25519-2019, secp256k1-2019), as retrieved on
11 December 2026.  Simplified: scoped contexts are flattened (`serviceEndpoint` is defined only
inside `service` in the DID v1 context). -/
structure ContextTerms where
  terms : String → List String := fun url =>
    if url == didV1Context then
      ["id", "type", "alsoKnownAs", "assertionMethod", "authentication", "capabilityDelegation",
       "capabilityInvocation", "controller", "keyAgreement", "service", "serviceEndpoint",
       "verificationMethod"]
    else if url == "https://w3id.org/security/suites/ed25519-2020/v1" then
      ["Ed25519Signature2020", "Ed25519VerificationKey2020", "assertionMethod", "authentication",
       "capabilityDelegation", "capabilityInvocation", "challenge", "controller", "created",
       "domain", "expires", "id", "keyAgreement", "nonce", "proof", "proofPurpose", "proofValue",
       "publicKeyMultibase", "revoked", "type", "verificationMethod"]
    else if url == "https://w3id.org/security/suites/jws-2020/v1" then
      ["JsonWebKey2020", "JsonWebSignature2020", "assertionMethod", "authentication",
       "capabilityDelegation", "capabilityInvocation", "challenge", "created", "domain",
       "expires", "id", "jws", "keyAgreement", "nonce", "privateKeyJwk", "proofPurpose",
       "publicKeyJwk", "type", "verificationMethod"]
    else if url == "https://w3id.org/security/suites/ed25519-2018/v1" then
      ["Ed25519Signature2018", "Ed25519VerificationKey2018", "assertionMethod", "authentication",
       "capabilityDelegation", "capabilityInvocation", "challenge", "controller", "created",
       "domain", "expires", "id", "jws", "keyAgreement", "nonce", "proof", "proofPurpose",
       "publicKeyBase58", "revoked", "type", "verificationMethod"]
    else if url == "https://w3id.org/security/suites/x25519-2019/v1" then
      ["X25519KeyAgreementKey2019", "controller", "id", "publicKeyBase58", "revoked", "type"]
    else if url == "https://w3id.org/security/suites/secp256k1-2019/v1" then
      ["EcdsaSecp256k1Signature2019", "EcdsaSecp256k1VerificationKey2019", "assertionMethod",
       "authentication", "blockchainAccountId", "capabilityDelegation", "capabilityInvocation",
       "challenge", "controller", "created", "domain", "expires", "id", "jws", "keyAgreement",
       "nonce", "proof", "proofPurpose", "publicKeyBase58", "publicKeyJwk", "publicKeyMultibase",
       "revoked", "type", "verificationMethod"]
    else []

/-- The terms defined via the `@context` entry (URL strings only; embedded context maps
contribute their keys). -/
def definedTerms (C : ContextTerms) (ctx : Value) : List String :=
  match ctx with
  | .string u => C.terms u
  | .list vs => vs.flatMap (fun v => match v with
      | .string u => C.terms u
      | .map kvs => kvs.map (·.1)
      | _ => [])
  | _ => []

/-- Keep only defined terms in a map and in the maps it contains (verification methods,
services); the content of `publicKeyJwk` is left alone (it is a JSON literal, not terms). -/
def dropUndefined (defs : List String) : Nat → Value → Value
  | 0, v => v
  | n + 1, .map kvs =>
    .map ((kvs.filter (fun p => defs.contains p.1)).map (fun p =>
      if p.1 == "publicKeyJwk" then p else (p.1, dropUndefined defs n p.2)))
  | n + 1, .set vs => .set (vs.map (dropUndefined defs n))
  | n + 1, .list vs => .list (vs.map (dropUndefined defs n))
  | _, v => v

/-- 6.3.1 "A conforming producer that generates a JSON-LD representation SHOULD NOT produce a
DID document that contains terms not defined via the @context" (checked to depth 4:
document, property values, their items, their entries). -/
def onlyDefinedTerms (C : ContextTerms) (doc : Value) (rse : Rse) : Bool :=
  let defs := match rse.find? (·.1 == "@context") with
    | some (_, c) => definedTerms C c
    | none => []
  (dropUndefined defs 4 doc).beq doc

/-- 6.3.2 the JSON-LD consumer: JSON consumption ("MUST be deserialized into the data model
according to the JSON representation consumption rules"), with the SHOULD "drop all terms
from a DID document that are not defined via the @context" applied before validation. -/
def consumeJsonLd (P : Params) (C : ContextTerms) (j : Json) : Except ConsumeError (Value × Rse) :=
  match j with
  | .obj _ =>
    match consumeJ docHint j with
    | .ok m =>
      let rse := m.entries.filter (fun p => knownRseKeys.contains p.1)
      let defs := match rse.find? (·.1 == "@context") with
        | some (_, c) => definedTerms C c
        | none => []
      let doc := dropUndefined defs 4 (Value.map (m.entries.filter (fun p => !knownRseKeys.contains p.1)))
      match checkDocument P doc with
      | [] => .ok (doc, rse)
      | vs => .error (.nonConforming vs)
    | .error e => .error e
  | _ => .error .rootNotObject

/-! ## JSON text -/

def hexDigitC (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- RFC 8259 7: escape a string. -/
def escapeStr (s : List Char) : List Char :=
  s.flatMap (fun c =>
    if c = '"' then ['\\', '"']
    else if c = '\\' then ['\\', '\\']
    else if c.toNat < 32 then ['\\', 'u', '0', '0', hexDigitC (c.toNat / 16), hexDigitC (c.toNat % 16)]
    else [c])

/-- RFC 8259 6: the decimal `mant / 10^frac`. -/
def printNum (m : Int) (f : Nat) : List Char :=
  let ds := (toString m.natAbs).toList
  let ds := if ds.length ≤ f then List.replicate (f + 1 - ds.length) '0' ++ ds else ds
  let body := if f = 0 then ds else ds.take (ds.length - f) ++ ['.'] ++ ds.drop (ds.length - f)
  if m < 0 then '-' :: body else body

mutual
/-- JSON text of a value (no insignificant whitespace). -/
def printJ : Json → List Char
  | .obj kvs => '{' :: printObj kvs ++ ['}']
  | .arr js => '[' :: printArr js ++ [']']
  | .str s => '"' :: escapeStr s.toList ++ ['"']
  | .num m f => printNum m f
  | .bool b => if b then "true".toList else "false".toList
  | .null => "null".toList
def printObj : List (String × Json) → List Char
  | [] => []
  | [(k, v)] => '"' :: escapeStr k.toList ++ ['"', ':'] ++ printJ v
  | (k, v) :: r => '"' :: escapeStr k.toList ++ ['"', ':'] ++ printJ v ++ [','] ++ printObj r
def printArr : List Json → List Char
  | [] => []
  | [v] => printJ v
  | v :: r => printJ v ++ [','] ++ printArr r
end

def Json.print (j : Json) : String := String.ofList (printJ j)

/-- Parsing JSON text (RFC 8259) is delegated: a parameter, with the one property the
consumers rely on (parsing printed text gives the value back). -/
structure JsonParser where
  parse : String → Option Json
  parse_print : ∀ j, parse j.print = some j

/-! ## The round trip (1.4: "A serialization format for the conforming document is
deterministic, bi-directional, and lossless") -/

mutual
/-- `v` is of the shape the hint `h` describes, contains no datetime, and its doubles carry
at least one fractional digit; sets and maps are duplicate-free. -/
def fits (h : Hint) : Value → Bool
  | .map kvs => noDupBy (· == ·) (kvs.map (·.1)) && fitsMap h kvs
  | .list vs => (match h with
      | .list h' => fitsList h' vs
      | .set _ => false
      | _ => fitsList .unknown vs)
  | .set vs => (match h with
      | .set h' => noDupBy Value.beq vs && fitsList h' vs
      | _ => false)
  | .datetime _ => false
  | .string _ => (match h with | .datetime => false | _ => true)
  | .integer _ => (match h with | .double => false | _ => true)
  | .double d => d.scale != 0
  | .boolean _ => true
  | .null => true
def fitsMap (h : Hint) : List (String × Value) → Bool
  | [] => true
  | (k, v) :: r => fits (h.field k) v && fitsMap h r
def fitsList (h : Hint) : List Value → Bool
  | [] => true
  | v :: r => fits h v && fitsList h r
end

theorem produceMap_keys : ∀ (kvs : List (String × Value)),
    (produceMap kvs).map (·.1) = kvs.map (·.1)
  | [] => rfl
  | (k, v) :: r => by simp [produceMap, produceMap_keys r]

mutual
/-- 6.2: consuming the JSON production of a value gives the value back (for values that fit
the hint and contain no datetime; datetimes: `Examples`). -/
theorem consume_produce (h : Hint) : ∀ (v : Value), fits h v = true → consumeJ h (produceJ v) = .ok v
  | .map kvs, hf => by
    simp only [fits, Bool.and_eq_true] at hf
    simp only [produceJ, consumeJ, produceMap_keys, hf.1, if_true, consumeMap_produce h kvs hf.2]
  | .list vs, hf => by
    cases h with
    | list h' =>
      simp only [fits] at hf
      simp only [produceJ, consumeJ, consumeList_produce h' vs hf]
    | set _ => simp [fits] at hf
    | unknown => simp only [fits] at hf; simp only [produceJ, consumeJ, consumeList_produce _ vs hf]
    | string => simp only [fits] at hf; simp only [produceJ, consumeJ, consumeList_produce _ vs hf]
    | datetime => simp only [fits] at hf; simp only [produceJ, consumeJ, consumeList_produce _ vs hf]
    | double => simp only [fits] at hf; simp only [produceJ, consumeJ, consumeList_produce _ vs hf]
    | map _ => simp only [fits] at hf; simp only [produceJ, consumeJ, consumeList_produce _ vs hf]
  | .set vs, hf => by
    cases h with
    | set h' =>
      simp only [fits, Bool.and_eq_true] at hf
      simp only [produceJ, consumeJ, consumeList_produce h' vs hf.2, hf.1, if_true]
    | _ => simp [fits] at hf
  | .datetime _, hf => by simp [fits] at hf
  | .string s, hf => by
    cases h <;> simp_all [fits, produceJ, consumeJ]
  | .integer i, hf => by
    cases h <;> simp_all [fits, produceJ, consumeJ]
  | .double d, hf => by
    have : d.scale ≠ 0 := by simpa [fits] using hf
    cases h <;> simp [produceJ, consumeJ, this]
  | .boolean b, _ => by simp [produceJ, consumeJ]
  | .null, _ => by simp [produceJ, consumeJ]
theorem consumeMap_produce (h : Hint) : ∀ (kvs : List (String × Value)), fitsMap h kvs = true →
    consumeMap h (produceMap kvs) = .ok kvs
  | [], _ => rfl
  | (k, v) :: r, hf => by
    simp only [fitsMap, Bool.and_eq_true] at hf
    simp only [produceMap, consumeMap, consume_produce (h.field k) v hf.1, consumeMap_produce h r hf.2]
theorem consumeList_produce (h : Hint) : ∀ (vs : List Value), fitsList h vs = true →
    consumeList h (produceList vs) = .ok vs
  | [], _ => rfl
  | v :: r, hf => by
    simp only [fitsList, Bool.and_eq_true] at hf
    simp only [produceList, consumeList, consume_produce h v hf.1, consumeList_produce h r hf.2]
end

end Owl2Verify.SemWeb.Full.DidCore
