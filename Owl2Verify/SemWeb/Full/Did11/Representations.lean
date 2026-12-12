import Owl2Verify.SemWeb.Full.Did11.Properties
/-!
# DID v1.1, Section 6: Representations

* 6.1 the requirements on every representation, conforming producer and conforming consumer
  (`RepresentationReqs`, `ConformingProducer`, `ConformingConsumer`);
* 6.2.1 the JSON production table (`produceJ`), 6.2.2 the consumption table (`consumeJ`, with
  the data model type of the entry as a `Hint`), the root-object rule;
* 6.2.3 the `@context` rules of the JSON-LD view, and the SHOULD-rule on undefined terms
  (the terms a context defines are a parameter);
* 6.2.4 the base context digest (the hash function is a parameter);
* 6.3 the media type `application/did`, and the 6.3.1 heuristic (non-normative).

The JSON text level (RFC 8259 parsing and printing) is not modelled: representations are JSON
trees (`Json`).  XSD datetimes and doubles are parameters with stated laws (`Codecs`).
-/

namespace Owl2Verify.SemWeb.Full.Did11

/-- A JSON number as written: sign, integer digits, fraction digits.  Simplified: exponent
notation is not modelled. -/
structure JNum where
  neg : Bool
  whole : Nat
  frac : List Nat
  deriving DecidableEq, Repr

def JNum.ofInt : Int → JNum
  | .ofNat n => ⟨false, n, []⟩
  | .negSucc n => ⟨true, n + 1, []⟩

def JNum.toInt (n : JNum) : Int := if n.neg then -(n.whole : Int) else (n.whole : Int)

theorem JNum.toInt_ofInt (i : Int) : (JNum.ofInt i).toInt = i := by
  cases i <;> rfl

/-- A JSON value (RFC 8259) as a tree. -/
inductive Json where
  | obj : List (String × Json) → Json
  | arr : List Json → Json
  | str : String → Json
  | num : JNum → Json
  | bool : Bool → Json
  | null : Json
  deriving Inhabited

mutual
def Json.beq : Json → Json → Bool
  | .obj a, .obj b => Json.beqObj a b
  | .arr a, .arr b => Json.beqArr a b
  | .str a, .str b => a == b
  | .num a, .num b => a == b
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

/-- What the representation delegates to XML Schema 1.1: printing a datetime "as an XML
Datetime normalized to UTC 00:00:00 and without sub-second decimal precision", parsing a
datetime, and the JSON number forms of doubles. -/
structure Codecs (DT DB : Type) where
  printDatetime : DT → String
  parseDatetime : String → Option DT
  /-- "A JSON Number with a decimal and fractional component". -/
  doubleToJson : DB → JNum
  doubleOfJson : JNum → Option DB

/-- The laws the production and consumption tables assume.  `parse_print` holds only for
datetimes that are already in normalised form (`normalized`). -/
structure Codecs.Lawful {DT DB : Type} (C : Codecs DT DB) (normalized : DT → Prop) : Prop where
  parse_print : ∀ d, normalized d → C.parseDatetime (C.printDatetime d) = some d
  double_frac : ∀ d, (C.doubleToJson d).frac ≠ []
  double_roundtrip : ∀ d, C.doubleOfJson (C.doubleToJson d) = some d

variable {DT DB : Type}

/-! ## 6.2.1 Production -/

mutual
/-- 6.2.1 production table: map → JSON Object, list → JSON Array (in order), set → JSON Array
(in order), datetime → JSON String (normalised XML datetime), string → JSON String, integer →
JSON Number without fraction, double → JSON Number with fraction, boolean → JSON Boolean,
null → JSON null. -/
def produceJ (C : Codecs DT DB) : Value DT DB → Json
  | .map kvs => .obj (produceMap C kvs)
  | .list vs => .arr (produceList C vs)
  | .set vs => .arr (produceList C vs)
  | .datetime d => .str (C.printDatetime d)
  | .string s => .str s
  | .integer i => .num (JNum.ofInt i)
  | .double d => .num (C.doubleToJson d)
  | .boolean b => .bool b
  | .null => .null
def produceMap (C : Codecs DT DB) : List (String × Value DT DB) → List (String × Json)
  | [] => []
  | (k, v) :: r => (k, produceJ C v) :: produceMap C r
def produceList (C : Codecs DT DB) : List (Value DT DB) → List Json
  | [] => []
  | v :: r => produceJ C v :: produceList C r
end

/-! ## 6.2.2 Consumption -/

/-- The data model type of the entry being consumed (the table's conditions "where the data
model entry value is a list or unknown", "is a set", "is a datetime", "is a double").
`either a b` is a value that may have either type (e.g. `controller`: string or set). -/
inductive Hint where
  | unknown
  | string
  | datetime
  | integer
  | double
  | list : Hint → Hint
  | set : Hint → Hint
  | map : List (String × Hint) → Hint
  | either : Hint → Hint → Hint
  deriving Inhabited, Repr

def Hint.isSet : Hint → Bool
  | .set _ => true
  | .either a b => a.isSet || b.isSet
  | _ => false

def Hint.elem : Hint → Hint
  | .set h => h
  | .list h => h
  | .either a b => if a.isSet || (match a with | .list _ => true | _ => false) then a.elem else b.elem
  | _ => .unknown

def Hint.isDatetime : Hint → Bool
  | .datetime => true
  | .either a b => a.isDatetime || b.isDatetime
  | _ => false

def Hint.isDouble : Hint → Bool
  | .double => true
  | .either a b => a.isDouble || b.isDouble
  | _ => false

def Hint.fieldsOf : Hint → Option (List (String × Hint))
  | .map fs => some fs
  | .either a b => match a.fieldsOf with | some fs => some fs | none => b.fieldsOf
  | _ => none

def Hint.field (h : Hint) (k : String) : Hint :=
  match h.fieldsOf with
  | some fs => ((fs.find? (·.1 == k)).map (·.2)).getD .unknown
  | none => .unknown

/-- Drop earlier items that occur again later (INFRA "append" to a set does nothing for an
item already present; order is immaterial for sets, Section 4). -/
def dedupFwd {α : Type} (eq : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => if xs.any (eq x) then dedupFwd eq xs else x :: dedupFwd eq xs

theorem dedupFwd_of_noDup {α : Type} (eq : α → α → Bool) :
    ∀ l : List α, noDupBy eq l = true → dedupFwd eq l = l
  | [], _ => rfl
  | x :: xs, h => by
    simp only [noDupBy, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [dedupFwd, h.1, dedupFwd_of_noDup eq xs h.2]

mutual
/-- 6.2.2 consumption table.  Simplified: when the JSON type does not match the entry's data
model type, the "unknown" row is used (a type error is then found by the Section 5 checks);
duplicate member names keep the last value, duplicate set items are dropped. -/
def consumeJ [BEq DT] [BEq DB] (C : Codecs DT DB) (h : Hint) : Json → Except String (Value DT DB)
  | .obj kvs => do
    let m ← consumeObj C h kvs
    pure (.map (dedupFwd (fun a b => a.1 == b.1) m))
  | .arr xs => do
    let vs ← consumeArr C h.elem xs
    pure (if h.isSet then .set (dedupFwd Value.beq vs) else .list vs)
  | .str s =>
    if h.isDatetime then
      match C.parseDatetime s with
      | some d => pure (.datetime d)
      | none => throw "invalid datetime"
    else pure (.string s)
  | .num n =>
    if n.frac.isEmpty && !h.isDouble then pure (.integer n.toInt)
    else match C.doubleOfJson n with
      | some d => pure (.double d)
      | none => throw "invalid double"
  | .bool b => pure (.boolean b)
  | .null => pure .null
def consumeObj [BEq DT] [BEq DB] (C : Codecs DT DB) (h : Hint) :
    List (String × Json) → Except String (List (String × Value DT DB))
  | [] => pure []
  | (k, j) :: r => do
    let v ← consumeJ C (h.field k) j
    let r' ← consumeObj C h r
    pure ((k, v) :: r')
def consumeArr [BEq DT] [BEq DB] (C : Codecs DT DB) (h : Hint) :
    List Json → Except String (List (Value DT DB))
  | [] => pure []
  | j :: r => do
    let v ← consumeJ C h j
    let r' ← consumeArr C h r
    pure (v :: r')
end

/-! ## Round trip: consumption inverts production on values that fit their hint -/

mutual
/-- `v` has the data model type `h` describes (so production followed by consumption gives
`v` back). -/
def fits [BEq DT] [BEq DB] (C : Codecs DT DB) (h : Hint) : Value DT DB → Bool
  | .map kvs => noDupBy (fun a b => a.1 == b.1) kvs && fitsMap C h kvs
  | .list vs => !h.isSet && fitsList C h.elem vs
  | .set vs => h.isSet && noDupBy Value.beq vs && fitsList C h.elem vs
  | .datetime d => h.isDatetime && C.parseDatetime (C.printDatetime d) == some d
  | .string _ => !h.isDatetime
  | .integer _ => !h.isDouble
  | .double _ => true
  | .boolean _ => true
  | .null => true
def fitsMap [BEq DT] [BEq DB] (C : Codecs DT DB) (h : Hint) : List (String × Value DT DB) → Bool
  | [] => true
  | (k, v) :: r => fits C (h.field k) v && fitsMap C h r
def fitsList [BEq DT] [BEq DB] (C : Codecs DT DB) (h : Hint) : List (Value DT DB) → Bool
  | [] => true
  | v :: r => fits C h v && fitsList C h r
end

section
variable [BEq DT] [BEq DB] (C : Codecs DT DB)

mutual
theorem consume_produce [LawfulBEq DT] (hfr : ∀ d, (C.doubleToJson d).frac ≠ [])
    (hdr : ∀ d, C.doubleOfJson (C.doubleToJson d) = some d) :
    ∀ (h : Hint) (v : Value DT DB), fits C h v = true → consumeJ C h (produceJ C v) = .ok v
  | h, .map kvs, hf => by
    simp only [fits, Bool.and_eq_true] at hf
    simp only [produceJ, consumeJ, consume_produce_map hfr hdr h kvs hf.2]
    simp [bind, Except.bind, pure, Except.pure, dedupFwd_of_noDup _ kvs hf.1]
  | h, .list vs, hf => by
    simp only [fits, Bool.and_eq_true, Bool.not_eq_true'] at hf
    simp only [produceJ, consumeJ, consume_produce_list hfr hdr h.elem vs hf.2]
    simp [bind, Except.bind, pure, Except.pure, hf.1]
  | h, .set vs, hf => by
    simp only [fits, Bool.and_eq_true] at hf
    simp only [produceJ, consumeJ, consume_produce_list hfr hdr h.elem vs hf.2]
    simp [bind, Except.bind, pure, Except.pure, hf.1.1, dedupFwd_of_noDup _ vs hf.1.2]
  | h, .datetime d, hf => by
    simp only [fits, Bool.and_eq_true, beq_iff_eq] at hf
    simp [produceJ, consumeJ, hf.1, hf.2, pure, Except.pure]
  | h, .string s, hf => by
    simp only [fits, Bool.not_eq_true'] at hf
    simp [produceJ, consumeJ, hf, pure, Except.pure]
  | h, .integer i, hf => by
    simp only [fits, Bool.not_eq_true'] at hf
    simp [produceJ, consumeJ, hf, pure, Except.pure, JNum.ofInt]
    cases i <;> rfl
  | h, .double d, _ => by
    have h1 : (C.doubleToJson d).frac.isEmpty = false := by
      cases e : (C.doubleToJson d).frac with
      | nil => exact absurd e (hfr d)
      | cons _ _ => rfl
    simp [produceJ, consumeJ, h1, hdr d, pure, Except.pure]
  | h, .boolean b, _ => by simp [produceJ, consumeJ, pure, Except.pure]
  | h, .null, _ => by simp [produceJ, consumeJ, pure, Except.pure]
theorem consume_produce_map [LawfulBEq DT] (hfr : ∀ d, (C.doubleToJson d).frac ≠ [])
    (hdr : ∀ d, C.doubleOfJson (C.doubleToJson d) = some d) :
    ∀ (h : Hint) (kvs : List (String × Value DT DB)), fitsMap C h kvs = true →
      consumeObj C h (produceMap C kvs) = .ok kvs
  | h, [], _ => by simp [produceMap, consumeObj, pure, Except.pure]
  | h, (k, v) :: r, hf => by
    simp only [fitsMap, Bool.and_eq_true] at hf
    simp [produceMap, consumeObj, consume_produce hfr hdr (h.field k) v hf.1,
      consume_produce_map hfr hdr h r hf.2, bind, Except.bind, pure, Except.pure]
theorem consume_produce_list [LawfulBEq DT] (hfr : ∀ d, (C.doubleToJson d).frac ≠ [])
    (hdr : ∀ d, C.doubleOfJson (C.doubleToJson d) = some d) :
    ∀ (h : Hint) (vs : List (Value DT DB)), fitsList C h vs = true →
      consumeArr C h (produceList C vs) = .ok vs
  | h, [], _ => by simp [produceList, consumeArr, pure, Except.pure]
  | h, v :: r, hf => by
    simp only [fitsList, Bool.and_eq_true] at hf
    simp [produceList, consumeArr, consume_produce hfr hdr h v hf.1,
      consume_produce_list hfr hdr h r hf.2, bind, Except.bind, pure, Except.pure]
end

end

/-! ## 6.2 JSON: root object, media type, representation-specific entries -/

/-- 6.1 "representation-specific entries map". -/
abbrev Rse (DT DB : Type) := List (String × Value DT DB)

/-- 6.3 / E.1: "There is one media type associated with the core data model ...
application/did." -/
def mediaTypeDid : String := "application/did"

/-- 6.2.3 / 6.2.4: the base context. -/
def didV11Context : String := "https://www.w3.org/ns/did/v1.1"

/-- The representation-specific entries known to this specification (`@context`, 6.2.3).  The
full list is in the DID Extensions repository (parameter of a consumer, `knownRse`). -/
def coreRseKeys : List String := ["@context"]

/-- The data model types of the core properties (for consumption). -/
def vmHint : Hint := .map [("id", .string), ("type", .string), ("controller", .string),
  ("publicKeyMultibase", .string), ("publicKeyJwk", .map [])]

def serviceHint : Hint := .map [("id", .string), ("type", .either .string (.set .string)),
  ("serviceEndpoint", .either .string (.set .unknown))]

def relHint : Hint := .set (.either .string vmHint)

def docHint : Hint := .map ([("id", .string), ("controller", .either .string (.set .string)),
  ("alsoKnownAs", .set .string), ("service", .set serviceHint),
  ("verificationMethod", .set vmHint)] ++ relationshipNames.map (fun r => (r, relHint)) ++
  [("@context", .either .string (.list .unknown))])

/-- 6.2.1 "All entries of a DID document MUST be included in the root JSON Object", together
with the representation-specific entries map. -/
def rootObject (C : Codecs DT DB) (doc : Rse DT DB) (rse : Rse DT DB) : Json :=
  .obj (produceMap C (rse ++ doc))

/-- 6.2.1 JSON production by a conforming producer: refuses a non-conforming DID document
(6.1 "MUST NOT produce non-conforming DIDs or DID documents"), serialises every entry, and
returns the media type `application/did` (6.1, 6.2.1). -/
def produceJson [BEq DT] [BEq DB] (P : Params DT DB) (C : Codecs DT DB) (doc : Value DT DB)
    (rse : Rse DT DB) : Except String (Json × String) :=
  match doc with
  | .map kvs =>
    if checkDocument P doc then .ok (rootObject C kvs rse, mediaTypeDid)
    else .error "non-conforming DID document"
  | _ => .error "a DID document is a map"

/-- 6.2.2 "If media type information is available to a conforming consumer and the media type
value is application/did, then the data structure being consumed is a DID document, and the
root element MUST be a JSON Object where all members of the object are entries of the DID
document.  A conforming consumer for a JSON representation that is consuming a DID document
with a root element that is not a JSON Object MUST report an error."  Representation-specific
entries (keys in `knownRse`) go into the returned map (6.1); the document must conform (6.1
"MUST produce errors when consuming non-conforming DIDs or DID documents"). -/
def consumeJson [BEq DT] [BEq DB] (P : Params DT DB) (C : Codecs DT DB) (knownRse : List String)
    (mediaType : String) (j : Json) : Except String (Value DT DB × Rse DT DB) :=
  if mediaType != mediaTypeDid then .error "unsupported media type"
  else match j with
    | .obj _ => do
      let v ← consumeJ C docHint j
      match v with
      | .map kvs =>
        let doc := Value.map (kvs.filter (fun p => !knownRse.contains p.1))
        let rse := kvs.filter (fun p => knownRse.contains p.1)
        if checkDocument P doc then pure (doc, rse) else throw "non-conforming DID document"
      | _ => throw "root is not a map"
    | _ => .error "root element is not a JSON Object"

/-! ## 6.2.3 JSON-LD -/

/-- 6.2.3 "@context: The JSON-LD Context is either a string or a list containing any
combination of strings and/or ordered maps." -/
def contextShapeOk : Value DT DB → Bool
  | .string _ => true
  | .list vs => vs.all (fun v => match v with | .string _ => true | .map _ => true | _ => false)
  | _ => false

/-- 6.2.3 "The serialized value of @context MUST be the JSON String
https://www.w3.org/ns/did/v1.1, or a JSON Array where the first item is the JSON String
https://www.w3.org/ns/did/v1.1 and the subsequent items are serialized according to the JSON
production rules." -/
def contextJsonOk : Json → Bool
  | .str s => s == didV11Context
  | .arr (.str s :: _) => s == didV11Context
  | _ => false

/-- 6.2.3 production for JSON-LD processing: JSON production plus a required `@context`
entry with the value above. -/
def produceJsonLd [BEq DT] [BEq DB] (P : Params DT DB) (C : Codecs DT DB) (doc : Value DT DB)
    (rse : Rse DT DB) : Except String (Json × String) :=
  match rse.find? (·.1 == "@context") with
  | some (_, ctx) =>
    if contextShapeOk ctx && contextJsonOk (produceJ C ctx) then produceJson P C doc rse
    else .error "invalid @context"
  | none => .error "production MUST include the @context entry"

/-- The terms each context URL defines (a parameter: the content of the context documents). -/
structure ContextTerms where
  terms : String → List String

/-- The terms defined via an `@context` value (URL strings; embedded maps contribute their
keys). -/
def definedTerms (T : ContextTerms) : Value DT DB → List String
  | .string u => T.terms u
  | .list vs => vs.foldr (fun v acc => match v with
      | .string u => T.terms u ++ acc
      | .map kvs => kvs.map (·.1) ++ acc
      | _ => acc) []
  | _ => []

/-- 6.2.3 "Conforming consumers that process a JSON-LD representation SHOULD drop all terms
from a DID document that are not defined via the @context" (top-level entries; simplified:
nested maps are not filtered). -/
def dropUndefinedTerms (defs : List String) : Value DT DB → Value DT DB
  | .map kvs => .map (kvs.filter (fun p => defs.contains p.1))
  | v => v

/-- 6.2.3 "A conforming producer that generates a JSON-LD representation SHOULD NOT produce a
DID document that contains terms not defined via the @context". -/
def onlyDefinedTerms [BEq DT] [BEq DB] (T : ContextTerms) (doc : Value DT DB) (rse : Rse DT DB) :
    Bool :=
  match rse.find? (·.1 == "@context"), doc with
  | some (_, ctx), .map kvs => kvs.all (fun p => (definedTerms T ctx).contains p.1)
  | _, _ => false

/-! ## 6.2.4 Remote Resource Integrity -/

/-- 6.2.4 "the following value is the hexadecimal encoded SHA2-256 digest value of the base
context file". -/
def baseContextDigest : String :=
  "ea216ecc1cb02cd39b693dba2250141e270ba0bf95890be107dd9a9e8e43de85"

/-- 6.2.4 "Implementations MUST treat the base context value, located at
https://www.w3.org/ns/did/v1.1, as already retrieved": a document loader whose answer for the
base context URL is a fixed local copy whose SHA-256 digest is `baseContextDigest`.  The hash
function and the file content are parameters. -/
structure BaseContextLoader where
  load : String → Option (List UInt8)
  sha256Hex : List UInt8 → String
  cached : List UInt8

def BaseContextLoader.ok (L : BaseContextLoader) : Prop :=
  L.load didV11Context = some L.cached ∧ L.sha256Hex L.cached = baseContextDigest

/-! ## 6.1 Requirements on representations, producers and consumers -/

/-- 6.1 "The requirements for all representations": deterministic production and consumption
rules (functions are deterministic by construction), a unique IANA-registered media type,
fragment processing rules conformant with Fragment (a parameter predicate), lossless
consumption of the lexical forms, representation-specific entries, and the SHOULD to register
the representation. -/
structure Representation (DT DB : Type) (Ser : Type) where
  mediaType : String
  produce : Value DT DB → Rse DT DB → Except String (Ser × String)
  consume : Ser → String → Except String (Value DT DB × Rse DT DB)
  /-- "fragment processing rules for its Media Type" (delegated to the media type). -/
  fragmentRules : String → Ser → Option Ser

structure RepresentationReqs {Ser : Type} (R : Representation DT DB Ser)
    (ianaRegistered : String → Prop) (fragmentConformant : (String → Ser → Option Ser) → Prop) :
    Prop where
  /-- "MUST be uniquely associated with an IANA-registered Media Type". -/
  media : ianaRegistered R.mediaType
  /-- "MUST define fragment processing rules ... conformant with ... Fragment". -/
  fragments : fragmentConformant R.fragmentRules
  /-- "the consumption process back into the data model is lossless". -/
  lossless : ∀ doc rse s mt, R.produce doc rse = .ok (s, mt) → R.consume s mt = .ok (doc, rse)

/-- 6.1 conforming producer: takes a data model and a representation-specific entries map,
returns the serialisation and the media type of the representation, never produces a
non-conforming DID document. -/
def ConformingProducer [BEq DT] [BEq DB] {Ser : Type} (P : Params DT DB)
    (R : Representation DT DB Ser) : Prop :=
  (∀ doc rse s mt, R.produce doc rse = .ok (s, mt) → mt = R.mediaType ∧ checkDocument P doc = true)

/-- 6.1 conforming consumer: determines the representation by media type, returns a
conforming DID document and the representation-specific entries, errors on non-conforming
input. -/
def ConformingConsumer [BEq DT] [BEq DB] {Ser : Type} (P : Params DT DB)
    (R : Representation DT DB Ser) (knownRse : List String) : Prop :=
  (∀ s mt, mt ≠ R.mediaType → ∃ e, R.consume s mt = .error e) ∧
  (∀ s mt doc rse, R.consume s mt = .ok (doc, rse) →
    checkDocument P doc = true ∧ (∀ p ∈ rse, knownRse.contains p.1 = true) ∧
    (∀ kvs, doc = .map kvs → ∀ p ∈ kvs, knownRse.contains p.1 = false))

/-- The JSON representation of 6.2 as a `Representation`. -/
def jsonRepresentation [BEq DT] [BEq DB] (P : Params DT DB) (C : Codecs DT DB) :
    Representation DT DB Json where
  mediaType := mediaTypeDid
  produce := produceJson P C
  consume j mt := consumeJson P C coreRseKeys mt j
  fragmentRules _ _ := none

theorem produceJson_conforming [BEq DT] [BEq DB] (P : Params DT DB) (C : Codecs DT DB) :
    ConformingProducer P (jsonRepresentation P C) := by
  intro doc rse s mt h
  simp only [jsonRepresentation, produceJson] at h
  split at h
  · split at h
    · rename_i hc
      simp at h
      exact ⟨h.2.symm, hc⟩
    · cases h
  · cases h

theorem consumeJson_conforming [BEq DT] [BEq DB] (P : Params DT DB) (C : Codecs DT DB) :
    ConformingConsumer P (jsonRepresentation P C) coreRseKeys := by
  refine ⟨?_, ?_⟩
  · intro s mt hmt
    simp only [jsonRepresentation, consumeJson]
    have : (mt != mediaTypeDid) = true := by simpa [jsonRepresentation] using hmt
    simp [this]
  · intro s mt doc rse h
    simp only [jsonRepresentation, consumeJson] at h
    split at h
    · cases h
    · split at h
      · simp only [bind, Except.bind] at h
        split at h
        · cases h
        · rename_i v _
          split at h
          · rename_i kvs
            split at h
            · rename_i hc
              simp [pure, Except.pure] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨hc, ?_, ?_⟩
              · intro p hp; simp [List.mem_filter] at hp; simpa using hp.2
              · intro kvs' e p hp
                cases e
                simp [List.mem_filter] at hp
                simpa using hp.2
            · cases h
          · cases h
      · cases h

/-! ## 6.3.1 Media type precision (non-normative heuristic) -/

/-- 6.3.1 steps for a payload tagged `application/json` or `application/ld+json`: the first
element of `@context` is the v1.1 context, and the top-level `id` is a DID. -/
def looksLikeDidDocument : Json → Bool
  | .obj kvs =>
    let ctxOk := match (kvs.find? (·.1 == "@context")).map (·.2) with
      | some (.str s) => s == didV11Context
      | some (.arr (.str s :: _)) => s == didV11Context
      | _ => false
    let idOk := match (kvs.find? (·.1 == "id")).map (·.2) with
      | some (.str s) => isDid s
      | _ => false
    ctxOk && idOk
  | _ => false

end Owl2Verify.SemWeb.Full.Did11
