import Owl2Verify.SemWeb.Full.VcSchemaBarcodes.Common
/-!
  Owl2Verify.SemWeb.Full.VcSchemaBarcodes.JsonSchema

  Verifiable Credentials JSON Schema Specification, W3C Candidate Recommendation Draft,
  4 February 2025 (https://www.w3.org/TR/2025/CRD-vc-json-schema-20250204/).

  Normative sections, in document order: 2 Data Model (2.1 JsonSchema, 2.2
  JsonSchemaCredential, 2.2.1 jsonSchema), 3 JSON Schema Specifications (table, 3.1 reserved
  keywords $id / $schema / title / description / lang / dir, 3.2 representations),
  4 Processing (version selection, 4.1 integrity validation, 4.2 evaluation outcomes),
  10 IANA Considerations (media types).  Sections 1, 5-9 and 11 are non-normative.

  Delegated (PARAMETERS, fields of `Env` / `Impl`): URL and URI-reference syntax, the
  Verifiable Credentials Data Model (conformance of a credential, identifier rules), validity
  of a JSON Schema document under its version (meta-schema), the JSON Schema evaluation of an
  instance against a schema for each supported version, YAML/OpenAPI parsing, canonical Unicode
  locale identifiers, dereferencing URLs, securing mechanisms (proof verification), and the
  hash functions behind `digestSRI`.

  A reference evaluator for a subset of JSON Schema 2020-12 (`Ref2020.validate`) is provided
  so that the document's Success / Failure examples can be checked; it is an instance of the
  `Impl.validator` parameter, not part of the translation of this document.
-/

namespace Owl2Verify.SemWeb.Full.VcSchemaBarcodes.JsonSchema

open Owl2Verify.SemWeb.Full.VcSchemaBarcodes
open Json

/-! ## Parameters -/

/-- Things the document delegates to other specifications. -/
structure Env where
  /-- [URL]: is the string a URL? -/
  isUrl : String → Bool
  /-- [JSON-SCHEMA] / RFC 3986: is the string a URI-reference? (3.1.1) -/
  isUriReference : String → Bool
  /-- 3.1.5: is the string a canonical Unicode locale identifier? -/
  isCanonicalLocale : String → Bool
  /-- [JSON-SCHEMA]: is `schema` a valid JSON Schema of the version whose `$schema` URI is
  given (meta-schema validity)? -/
  isValidSchemaFor : String → Json → Bool
  /-- [VC-DATA-MODEL-2.0]: is the value a conforming verifiable credential? -/
  isConformingVc : Json → Bool
  /-- [VC-DATA-MODEL-2.0]: does an `id` value follow the identifier guidance of the data
  model (used for `credentialSubject.id`, 2.2)? -/
  vcIdOk : String → Bool

/-! ## Section 2: Data Model -/

/-- Section 2: the two data models: "JsonSchema for usage of a [JSON-SCHEMA] directly in a
credentialSchema property, and JsonSchemaCredential for usage of a [JSON-SCHEMA] represented as
a verifiable credential". -/
inductive SchemaKind where
  | jsonSchema
  | jsonSchemaCredential
  deriving DecidableEq, Repr

/-- The `type` value naming each kind. -/
def SchemaKind.typeName : SchemaKind → String
  | .jsonSchema => "JsonSchema"
  | .jsonSchemaCredential => "JsonSchemaCredential"

/-- Read the kind of a `credentialSchema` entry from its `type`.  "The type property MUST be
JsonSchema" (2.1) / "MUST be JsonSchemaCredential" (2.2): read as the type value being exactly
that one name (a string, or an array holding only it). -/
def entryKind (e : Json) : Option SchemaKind :=
  if e.types == ["JsonSchema"] then some .jsonSchema
  else if e.types == ["JsonSchemaCredential"] then some .jsonSchemaCredential
  else none

/-- The `credentialSchema` entries of a credential (one object or an array of objects, as the
VC Data Model allows). -/
def credentialSchemas (vc : Json) : List Json :=
  match vc.get? "credentialSchema" with
  | some v => v.oneOrMany
  | none => []

/-- 2.1 table, `id`: "The value MUST be a URL that identifies the schema associated with the
verifiable credential."  2.2 table, `id`: "MUST be a URL that identifies the verifiable
credential which contains a credential schema."  The identifying relation is semantic; only
the URL form is checked. -/
def entryIdOk (env : Env) (e : Json) : Bool :=
  match e.getStr? "id" with
  | some u => env.isUrl u
  | none => false

/-- 2.1 / 2.2: a well-formed `credentialSchema` entry: an object with a URL `id` and a `type`
of `JsonSchema` or `JsonSchemaCredential`.  An optional `digestSRI` (4.1) is allowed. -/
def entryWF (env : Env) (e : Json) : Bool :=
  e.isObj && entryIdOk env e && (entryKind e).isSome

/-- 2.1: "When dereferencing the id property associated with the JsonSchema type value the
result is a valid JSON Schema document according to its specification version." `deref` is
the (delegated) dereferencing of a URL. -/
def jsonSchemaDerefOk (env : Env) (deref : String → Option Json) (e : Json) : Bool :=
  match e.getStr? "id" with
  | none => false
  | some u =>
      match deref u with
      | none => false
      | some s =>
          match s.getStr? "$schema" with
          | some v => env.isValidSchemaFor v s
          | none => false

/-- 2.2: the value the `credentialSchema` property of a JsonSchemaCredential "MUST always be
set to" (verbatim from the document; the digest "might change during Candidate
Recommendation"). -/
def fixedCredentialSchema : Json :=
  obj [("id", str "https://www.w3.org/ns/credentials/json-schema/v2.json"),
       ("type", str "JsonSchema"),
       ("digestSRI", str "sha384-S57yQDg1MTzF56Oi9DbSQ14u7jBy0RDdx0YbeV7shwhCS88G8SCXeFq82PafhCrW")]

/-- 2.2.1 jsonSchema: "The value of the jsonSchema property MUST be a valid [JSON-SCHEMA]."
Validity of a schema is relative to the version named by its `$schema` (delegated); a value
without `$schema` is not a valid schema for this document (3.1.2, 4). -/
def validJsonSchema (env : Env) (s : Json) : Bool :=
  match s with
  | .bool _ => false   -- boolean schemas carry no `$schema`, which 3.1.2 requires
  | _ =>
      match s.getStr? "$schema" with
      | some v => env.isValidSchemaFor v s
      | none => false

/-- 2.2: the conditions on the dereferenced verifiable credential of a JsonSchemaCredential:
* it is a conforming verifiable credential (VC Data Model, delegated);
* table: "The type property MUST be JsonSchemaCredential" (read as: includes it; every example
  has `["VerifiableCredential", "JsonSchemaCredential"]`, see Observations);
* "The credentialSubject property MUST contain two properties: type – the value of which MUST
  be JsonSchema; jsonSchema – an object which contains a valid JSON Schema" (read as: at least
  these two; the table also constrains `credentialSubject.id`);
* table: "The credentialSubject's id property MUST follow the guidance provided for
  identifiers in the [VC-DATA-MODEL-2.0]" (checked when `id` is present);
* "The value of the credentialSchema property MUST always be set to" `fixedCredentialSchema`
  (compared member-order-insensitively). -/
def schemaCredentialWF (env : Env) (vc : Json) : Bool :=
  env.isConformingVc vc &&
  vc.hasType "JsonSchemaCredential" &&
  (match vc.get? "credentialSubject" with
   | some cs =>
       cs.isObj &&
       cs.types == ["JsonSchema"] &&
       (match cs.get? "jsonSchema" with
        | some s => s.isObj && validJsonSchema env s
        | none => false) &&
       (match cs.get? "id" with
        | some (.str i) => env.vcIdOk i
        | some _ => false
        | none => true)
   | none => false) &&
  (match vc.get? "credentialSchema" with
   | some v => Json.equiv 16 v fixedCredentialSchema
   | none => false)

/-- 2.2: dereferencing the id of a JsonSchemaCredential entry yields a credential meeting
`schemaCredentialWF`. -/
def schemaCredentialDerefOk (env : Env) (deref : String → Option Json) (e : Json) : Bool :=
  match e.getStr? "id" with
  | none => false
  | some u =>
      match deref u with
      | some vc => schemaCredentialWF env vc
      | none => false

/-- 2.2.1: "The term is intended to be used with the 2.2 JsonSchemaCredential type only"
(and the Note in 2.1: "The jsonSchema property is only to be used when the JsonSchema class
instance is the object of the credentialSubject property within a JsonSchemaCredential
instance").  Not a MUST; given as a check. -/
def jsonSchemaUseOk (vc : Json) : Bool :=
  match vc.get? "credentialSubject" with
  | some cs =>
      cs.oneOrMany.all (fun s => !(s.has "jsonSchema") || vc.hasType "JsonSchemaCredential")
  | none => true

/-! ## Section 3: JSON Schema Specifications -/

/-- A row of the table in section 3. -/
structure SpecRow where
  /-- JSON Schema Specification. -/
  name : String
  /-- Date of Publication. -/
  date : String
  /-- `$schema` URI. -/
  uri : String
  /-- Required. -/
  required : Bool
  deriving DecidableEq, Repr

/-- Section 3 table (one row). -/
def specTable : List SpecRow :=
  [⟨"JSON-SCHEMA-2020-12", "10 June 2022", "https://json-schema.org/draft/2020-12/schema", true⟩]

/-- The `$schema` URI of JSON Schema 2020-12. -/
def draft202012 : String := "https://json-schema.org/draft/2020-12/schema"

/-- An implementation (a JSON Schema validator setup): which `$schema` versions it supports and
the evaluation it performs for a supported version (delegated to [JSON-SCHEMA]). -/
structure Impl where
  /-- Does the implementation support the version with this `$schema` URI? -/
  supports : String → Bool
  /-- Evaluation of an instance against a schema for the version with this `$schema` URI:
  `true` if the instance is valid against the schema. -/
  validator : String → Json → Json → Bool

/-- Section 3: "implementers MUST provide support for JSON Schema specifications where, in the
following table, the required column's value is yes"; section 4: "Conformant implementers MUST
support JSON Schema specification versions marked as required".  "Implementers MAY support JSON
Schema specification versions not marked as required" (no constraint). -/
def ImplConforms (impl : Impl) : Prop :=
  ∀ r ∈ specTable, r.required = true → impl.supports r.uri = true

/-- 4: "Implementers SHOULD choose validators which ... are able to limit validation to the JSON
Schema specifications supported by this document" (a SHOULD, as a predicate). -/
def ImplLimitedToTable (impl : Impl) : Prop :=
  ∀ u, impl.supports u = true → ∃ r ∈ specTable, r.uri = u

/-- Section 3.1: the keywords this document singles out. "SHOULD NOT be used in conflicting
ways, such as redefining these keywords" is a usage rule without data content. -/
def emphasisedKeywords : List String := ["$id", "$schema", "title", "description", "lang", "dir"]

/-- 3.1.1: "The $id MUST be present, and its value MUST represent a valid URI-reference". -/
def idKeywordOk (env : Env) (s : Json) : Bool :=
  match s.getStr? "$id" with
  | some u => env.isUriReference u
  | none => false

/-- 3.1.1: "It is RECOMMENDED that the value of the $id property match the id value in the
credentialSchema object of a verifiable credential, and that the value of the $id is a
dereferenceable URL."  (Dereferenceability is approximated by URL syntax.) -/
def idRecommended (env : Env) (entry s : Json) : Bool :=
  match s.getStr? "$id", entry.getStr? "id" with
  | some a, some b => a == b && env.isUrl a
  | _, _ => false

/-- 3.1.2: "This property MUST be present in each schema. For example, when constructing a
schema for Draft 2020-12 the value of the $schema identifier MUST be
https://json-schema.org/draft/2020-12/schema."  Presence (as a string) is checked here; the
value-per-version rule is the table of section 3 (`specTable`). -/
def schemaKeywordOk (s : Json) : Bool := (s.getStr? "$schema").isSome

/-- 3.1.3 / 3.1.4: "It is RECOMMENDED that all JSON Schemas include the optional title
[description] property". -/
def titleDescRecommended (s : Json) : Bool := s.has "title" && s.has "description"

/-- 3.1.5: "The value of this field MUST be a canonical unicode locale identifier." -/
def langOk (env : Env) (s : Json) : Bool :=
  match s.get? "lang" with
  | none => true
  | some (.str l) => env.isCanonicalLocale l
  | some _ => false

/-- 3.1.5: "When absent, implementers MUST assume that the value of this property is und." -/
def effectiveLang (s : Json) : String := (s.getStr? "lang").getD "und"

/-- 3.1.6: the text-directions "ltr", "rtl", "auto" (default). -/
inductive TextDirection where
  | ltr
  | rtl
  | auto
  deriving DecidableEq, Repr

/-- 3.1.6: text-direction from a string. -/
def TextDirection.ofString? : String → Option TextDirection
  | "ltr" => some .ltr
  | "rtl" => some .rtl
  | "auto" => some .auto
  | _ => none

/-- 3.1.6: "The value of this property MUST be a text-direction." -/
def dirOk (s : Json) : Bool :=
  match s.get? "dir" with
  | none => true
  | some (.str d) => (TextDirection.ofString? d).isSome
  | some _ => false

/-- 3.1.6: "When absent, implementers MUST assume that the value of this property is "auto"."
(A present but invalid value is not given a meaning; it falls back to auto here.) -/
def effectiveDir (s : Json) : TextDirection :=
  match s.getStr? "dir" with
  | some d => (TextDirection.ofString? d).getD .auto
  | none => .auto

/-- Section 3.1: the MUST-level conditions on a JSON Schema used as a credential schema:
`$id` (3.1.1), `$schema` (3.1.2), `lang` (3.1.5), `dir` (3.1.6). -/
def schemaDocWF (env : Env) (s : Json) : Bool :=
  idKeywordOk env s && schemaKeywordOk s && langOk env s && dirOk s

/-- 3.2: representations of a JSON Schema: JSON ([RFC8259], `.json`) or, by permission, the
YAML representation of the OpenAPI Specification 3.1.0 (`.yaml`). -/
inductive Representation where
  | json
  | yaml
  deriving DecidableEq, Repr

/-- 3.2: file extensions. -/
def Representation.extension : Representation → String
  | .json => ".json"
  | .yaml => ".yaml"

/-- 3.2 Note: "YAML representations of JSON Schemas can only be used with credential schemas
whose type is JsonSchema." (A note, hence non-normative; included as the stated rule.) -/
def representationAllowed : Representation → SchemaKind → Bool
  | .json, _ => true
  | .yaml, k => k == .jsonSchema

/-- 3.2: reading a schema text in a representation; YAML parsing is delegated. -/
def readSchema (yamlToJson : String → Option Json) : Representation → String → Option Json
  | .json, t => Json.parse t
  | .yaml, t => yamlToJson t

/-! ## Section 4: Processing -/

/-- 4.2: "Validation MUST result in one of the following three possible outcomes". -/
inductive Outcome where
  /-- "The credential is considered to be valid against the given credential schema." -/
  | success
  /-- "The credential is not considedred to be valid against the given credential schema." -/
  | failure
  /-- "The credential could not be validated." -/
  | indeterminate
  deriving DecidableEq, Repr

/-- Section 4 and 4.2: evaluate a credential against a schema.
* "switching on the schema's $schema property and picking the corresponding validator";
* "Schemas without a $schema property are not considered valid and MUST NOT be processed":
  the validator is not called; the outcome is `indeterminate` (the document names no outcome
  for this case; see Observations);
* "Implementers MUST return this outcome [Indeterminate] when they encounter a schema whose
  version they do not support";
* otherwise Success or Failure as the version's validator decides. -/
def evaluate (impl : Impl) (schema credential : Json) : Outcome :=
  match schema.getStr? "$schema" with
  | none => .indeterminate
  | some v =>
      if impl.supports v then
        (if impl.validator v schema credential then .success else .failure)
      else .indeterminate

/-- 4: a schema without `$schema` is never processed: the outcome does not depend on the
validator. -/
theorem evaluate_no_schema_not_processed (i₁ i₂ : Impl) (s c : Json)
    (h : s.getStr? "$schema" = none) :
    evaluate i₁ s c = evaluate i₂ s c ∧ evaluate i₁ s c = .indeterminate := by
  simp [evaluate, h]

/-- 4.2: an unsupported version gives Indeterminate. -/
theorem evaluate_unsupported (impl : Impl) (s c : Json) (v : String)
    (h : s.getStr? "$schema" = some v) (hv : impl.supports v = false) :
    evaluate impl s c = .indeterminate := by
  simp [evaluate, h, hv]

/-- 4.2: with a supported version the outcome is Success or Failure, never Indeterminate. -/
theorem evaluate_supported (impl : Impl) (s c : Json) (v : String)
    (h : s.getStr? "$schema" = some v) (hv : impl.supports v = true) :
    evaluate impl s c ≠ .indeterminate := by
  simp only [evaluate, h, hv, ite_true]
  split <;> simp

/-! ### 4.1 Integrity Validation -/

/-- Standard base64 (RFC 4648 section 4), used by Subresource Integrity, decoded by mapping its
two extra characters onto base64url. -/
def b64StdDecode (s : List Char) : Option Bytes :=
  b64uDecode (s.map (fun c => if c = '+' then '-' else if c = '/' then '_' else c))

/-- Split a list at the first `c`. -/
def splitFirst (c : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | d :: ds => if d = c then some ([], ds) else (splitFirst c ds).map (fun p => (d :: p.1, p.2))

/-- 4.1: "Credential Schemas of type JsonSchema MAY be annotated with integrity information by
adding the digestSRI property ... using the method specified in Integrity of Related Resources"
(VC Data Model 2.0, 5.3: an SRI string `<alg>-<base64 digest>`).  `hashFor` maps an SRI
algorithm name (`sha256`, `sha384`, `sha512`) to the hash function (delegated).  The SRI
grammar is simplified to a single hash expression without options. -/
def sriMatches (hashFor : String → Option (Bytes → Bytes)) (sri : String) (resource : Bytes) :
    Bool :=
  match splitFirst '-' sri.toList with
  | none => false
  | some (alg, dig) =>
      match hashFor (String.ofList alg), b64StdDecode dig with
      | some h, some d => h resource == d
      | _, _ => false

/-- Securing and fetching, delegated (4.1). -/
structure Fetch where
  /-- Dereference a URL to a JSON value (schema resolution). -/
  deref : String → Option Json
  /-- The bytes of the resource at a URL (for digests). -/
  derefBytes : String → Option Bytes
  /-- "validated according to the rules set out in the aforementioned securing
  specifications" (Securing Verifiable Credentials, delegated). -/
  securedOk : Json → Bool
  /-- "the method specified in Integrity of Related Resources" (VC Data Model 2.0, delegated):
  whether the `digestSRI` value matches the bytes of the resource.  `sriMatches` is a
  one-expression instance used to check the examples. -/
  integrityOk : String → Bytes → Bool

/-- 3.1.1 with dereferencing made explicit: the `$id` matches the entry's `id`, is a URL, and
dereferencing it (HTTP, delegated: `Fetch.deref`) gives a resource. -/
def idRecommendedDeref (env : Env) (f : Fetch) (entry s : Json) : Bool :=
  idRecommended env entry s &&
  match s.getStr? "$id" with
  | some a => (f.deref a).isSome
  | none => false

/-- Result of processing one `credentialSchema` entry. -/
inductive EntryResult where
  /-- The evaluation outcome of 4.2. -/
  | outcome (o : Outcome)
  /-- The entry, its resolution, its integrity check (4.1) or the secured schema credential
  failed before evaluation.  The document does not say which 4.2 outcome this is
  (see Observations). -/
  | preEvaluationError (why : String)
  deriving DecidableEq, Repr

/-- Processing of one `credentialSchema` entry of a credential, in the order section 4 gives:
* JsonSchema: dereference `id`; if `digestSRI` is present, check it first ("It is RECOMMENDED
  that validation of the integrity of the schema be done before evaluation"); evaluate;
* JsonSchemaCredential: dereference `id`; "Secured credentials representing credential schemas
  SHOULD first be validated according to the rules set out in the aforementioned securing
  specifications before proceeding"; check the 2.2 conditions; evaluate against
  `credentialSubject.jsonSchema`. -/
def processEntry (env : Env) (f : Fetch) (impl : Impl) (credential e : Json) : EntryResult :=
  if !(entryWF env e) then .preEvaluationError "malformed credentialSchema entry" else
  match e.getStr? "id", entryKind e with
  | some u, some .jsonSchema =>
      match f.deref u with
      | none => .preEvaluationError "schema resolution failed"
      | some s =>
          let integ : Bool := match e.getStr? "digestSRI" with
            | none => true
            | some sri => match f.derefBytes u with
              | some b => f.integrityOk sri b
              | none => false
          if !integ then .preEvaluationError "digestSRI mismatch"
          else .outcome (evaluate impl s credential)
  | some u, some .jsonSchemaCredential =>
      match f.deref u with
      | none => .preEvaluationError "schema resolution failed"
      | some vc =>
          if !(f.securedOk vc) then .preEvaluationError "securing verification failed"
          else if !(schemaCredentialWF env vc) then
            .preEvaluationError "not a valid JsonSchemaCredential"
          else match (vc.get? "credentialSubject").bind (fun cs => cs.get? "jsonSchema") with
            | some s => .outcome (evaluate impl s credential)
            | none => .preEvaluationError "no jsonSchema"
  | _, _ => .preEvaluationError "malformed credentialSchema entry"

/-- All entries of a credential (the document does not combine several results; 5.6 combines
schemas inside one schema with allOf/anyOf/oneOf). -/
def processCredential (env : Env) (f : Fetch) (impl : Impl) (credential : Json) :
    List EntryResult :=
  (credentialSchemas credential).map (processEntry env f impl credential)

/-! ## Section 10: IANA Considerations -/

/-- 10.1.1 / 10.1.2: media types that SHOULD be used when transmitting, per kind and
representation. -/
def mediaTypesShould : SchemaKind → Representation → List String
  | .jsonSchema, .json => ["application/schema+json"]
  | .jsonSchema, .yaml => ["application/openapi+yaml", "application/yaml"]
  | .jsonSchemaCredential, _ => ["application/vc", "application/vc+jwt", "application/vc+sd-jwt"]

/-- 10.1.1 / 10.1.2: media types a client MAY accept.  For JsonSchema as JSON:
application/schema+json or application/json; YAML: application/openapi+yaml or
application/yaml ("MAY be used"); JsonSchemaCredential: "any of these types". -/
def mediaTypesMayAccept : SchemaKind → Representation → List String
  | .jsonSchema, .json => ["application/schema+json", "application/json"]
  | k, r => mediaTypesShould k r

/-- Every SHOULD-type is acceptable. -/
theorem should_sub_accept (k : SchemaKind) (r : Representation) (m : String)
    (h : m ∈ mediaTypesShould k r) : m ∈ mediaTypesMayAccept k r := by
  cases k <;> cases r <;> simp_all [mediaTypesShould, mediaTypesMayAccept]

/-! ## A reference evaluator for a subset of JSON Schema 2020-12 (instance of `validator`) -/

namespace Ref2020

/-- Configuration of the reference evaluator. -/
structure Config where
  /-- Is `format` an assertion?  In JSON Schema 2020-12 the default vocabulary treats
  `format` as an annotation only (2020-12 Validation, 7.2.1); assertion needs the
  format-assertion vocabulary or an explicit option. -/
  assertFormat : Bool
  /-- Format checkers (e.g. "email"), delegated. -/
  formatOk : String → Json → Bool
  /-- Resolution of `$ref` values (absolute URIs only in this subset). -/
  resolveRef : String → Option Json

/-- 2020-12 Validation 6.1.1 `type`. -/
def typeMatches (t : String) (i : Json) : Bool :=
  match t, i with
  | "object", .obj _ => true
  | "array", .arr _ => true
  | "string", .str _ => true
  | "integer", .num _ => true
  | "number", .num _ => true
  | "boolean", .bool _ => true
  | "null", .null => true
  | _, _ => false

/-- A keyword check that holds when the keyword is absent. -/
def kw (s : Json) (k : String) (f : Json → Bool) : Bool :=
  match s.get? k with
  | some v => f v
  | none => true

/-- Evaluate an instance against a schema (subset: boolean schemas, `type`, `enum`, `const`,
`required`, `properties`, `additionalProperties`, `items`, `allOf`, `anyOf`, `oneOf`, `not`,
`$ref`, `format`; other keywords are ignored as unknown keywords are).  Fuel bounds the
nesting / `$ref` depth; out of fuel counts as invalid. -/
def validate (cfg : Config) : Nat → Json → Json → Bool
  | 0, _, _ => false
  | _+1, .bool b, _ => b
  | n+1, s@(.obj _), i =>
      kw s "type" (fun t => match t with
        | .str x => typeMatches x i
        | .arr xs => xs.any (fun x => match x with
            | .str y => typeMatches y i
            | _ => false)
        | _ => false) &&
      kw s "enum" (fun e => match e with
        | .arr xs => xs.any (fun x => Json.equiv 32 x i)
        | _ => false) &&
      kw s "const" (fun c => Json.equiv 32 c i) &&
      kw s "required" (fun r => match i, r with
        | .obj _, .arr xs => xs.all (fun x => match x with
            | .str k => i.has k
            | _ => false)
        | .obj _, _ => false
        | _, _ => true) &&
      kw s "properties" (fun ps => match ps, i with
        | .obj pkvs, .obj _ => pkvs.all (fun p => match i.get? p.1 with
            | some iv => validate cfg n p.2 iv
            | none => true)
        | _, _ => true) &&
      kw s "additionalProperties" (fun ap => match i with
        | .obj ikvs => ikvs.all (fun p =>
            match s.get? "properties" with
            | some (.obj pkvs) =>
                if pkvs.any (fun q => q.1 == p.1) then true else validate cfg n ap p.2
            | _ => validate cfg n ap p.2)
        | _ => true) &&
      kw s "items" (fun it => match i with
        | .arr xs => xs.all (fun x => validate cfg n it x)
        | _ => true) &&
      kw s "allOf" (fun a => match a with
        | .arr xs => xs.all (fun x => validate cfg n x i)
        | _ => false) &&
      kw s "anyOf" (fun a => match a with
        | .arr xs => xs.any (fun x => validate cfg n x i)
        | _ => false) &&
      kw s "oneOf" (fun a => match a with
        | .arr xs => (xs.filter (fun x => validate cfg n x i)).length == 1
        | _ => false) &&
      kw s "not" (fun x => !(validate cfg n x i)) &&
      kw s "$ref" (fun r => match r with
        | .str u => match cfg.resolveRef u with
            | some t => validate cfg n t i
            | none => false
        | _ => false) &&
      kw s "format" (fun f => !cfg.assertFormat || match f with
        | .str fn => cfg.formatOk fn i
        | _ => true)
  | _+1, _, _ => false

/-- A stand-in e-mail format check (RFC 5321 Mailbox is delegated): a string with exactly one
`@`, non-empty on both sides, and no space.  Non-strings pass, as 2020-12 `format` only
applies to strings. -/
def simpleEmail : String → Json → Bool
  | "email", .str s =>
      let cs := s.toList
      (cs.filter (· = '@')).length == 1 && !(cs.contains ' ') &&
      cs.head? != some '@' && cs.getLast? != some '@'
  | _, _ => true

/-- The reference implementation: supports exactly 2020-12 (the required row of the table). -/
def impl (cfg : Config) : Impl where
  supports := fun u => u == draft202012
  validator := fun _ s i => validate cfg 64 s i

/-- The reference implementation conforms to section 3 / 4. -/
theorem impl_conforms (cfg : Config) : ImplConforms (impl cfg) := by
  intro r hr _
  simp [specTable] at hr
  subst hr
  simp [impl, draft202012]

/-- ... and supports only versions of the table (the 4 SHOULD). -/
theorem impl_limited (cfg : Config) : ImplLimitedToTable (impl cfg) := by
  intro u h
  refine ⟨specTable.head (by simp [specTable]), by simp [specTable], ?_⟩
  simp [impl, draft202012] at h
  simp [specTable, h]

end Ref2020

end Owl2Verify.SemWeb.Full.VcSchemaBarcodes.JsonSchema
