import Owl2Verify.SemWeb.Full.VerifiableCredentials.BaseContext
import Owl2Verify.SemWeb.Full.VerifiableCredentials.Graphs
import Owl2Verify.SemWeb.Full.VerifiableCredentials.TermScope

/-!
# Verifiable Credentials Data Model v2.0: conformance of a JSON document (sections 1.3, 4, 5, 6)

`checkDocument env j` returns the list of violated requirements (empty = conforming).  Every
"MUST" of sections 4, 5 and 6 that can be decided on a JSON value is a constructor of `Req`.
`SHOULD`-level advice is reported separately as `Warn`.  Everything the specification delegates
(URL syntax, processability of a context as JSON-LD, the context files other than the base one)
is a field of `Env`.
-/

namespace Owl2Verify.SemWeb.Full.VerifiableCredentials

/-! ## Parameters -/

/-! `ContextInfo` (what a context URL defines) is declared in `TermScope`. -/

/-- The parameters of the conformance check: everything the document delegates to other
specifications.  The defaults are the reference instantiation `approx*` of `Basic`. -/
structure Env where
  /-- "URL" of the URL Standard (section 2). -/
  isUrl : String → Bool := approxIsUrl
  /-- "data: URL [RFC2397]" (section 4.13); completion pass: the grammar of RFC 2397 (was the
  approximation `approxIsDataUrl`). -/
  isDataUrl : String → Bool := isDataUrlRfc2397
  /-- "valid media type as listed in the IANA Media Types registry" (section 5.3). -/
  isMediaType : String → Bool := approxIsMediaType
  /-- "well-formed Language-Tag as defined by BCP47" (section 11.1). -/
  isLangTag : String → Bool := approxWellFormedLangTag
  /-- digest strings of VC Data Integrity "digestMultibase" (section 5.3). -/
  isDigestMultibase : String → Bool := fun s => !s.toList.isEmpty
  /-- What the context at a URL defines; `none` = the context is unknown to this check. -/
  contextInfo : String → Option ContextInfo
  /-- "each is processable as a JSON-LD Context" for inline objects (section 4.3). -/
  contextProcessable : Json → Bool := fun _ => true
  /-- "compacted JSON-LD document" (sections 1.3 and 6.1). -/
  isCompacted : Json → Bool := fun j => j.isObj
  /-- Section 4.3, "The value of the @context property MUST be an ordered set": whether a bare
  JSON string counts as an ordered set of one item (the JSON-LD reading, default) or not (the
  reading of the W3C VC JSON Schema, which requires an array).  Completion pass: both readings
  are available (review NAP-49). -/
  contextStringIsSet : Bool := true
  /-- The document as a whole has been secured by a mechanism whose securing information is not
  visible in it: an enveloping proof, or an embedded proof already removed by the verification
  algorithm of 5.13 ("without including any securing mechanism information, such as proof").
  Used by 4.13 ("MUST express information that is secured using a securing mechanism") for the
  credentials of a presentation. -/
  outerSecured : Bool := false

/-- Reference instantiation: the base context, the undefined-terms context and the example
context (an `@vocab` context) are known; every other context is unknown. -/
def refEnv : Env where
  contextInfo := fun u =>
    if u == baseContextUrl then some ⟨allBaseTermNamesLit, false⟩
    else if u == undefinedTermsContextUrl then some ⟨[], true⟩
    else if u == examplesContextUrl then some ⟨[], true⟩
    else none

/-! ## The requirements -/

/-- One constructor per decidable "MUST" (or equivalent normative sentence). -/
inductive Req where
  -- 1.3, 6.1
  | documentNotObject
  | notCompactedJsonLd
  | neitherCredentialNorPresentation
  | notSecured
  -- 4.3, 5.2, B.1
  | contextMissing
  | contextShape
  | contextFirstNotBase
  | contextItemInvalid
  | contextItemNotProcessable
  | contextDuplicate
  | undefinedTermsContextMissing
  | protectedTermRedefined
  -- 4.4
  | idNotUrl
  -- 4.5
  | typeMissing
  | typeInvalid
  | typeMissingVerifiableCredential
  -- 4.6, 11.1
  | nameInvalid
  | descriptionInvalid
  | langValueMissingValue
  | langValueExtraKey
  | langValueDirectionInvalid
  -- 4.7
  | issuerMissing
  | issuerInvalid
  -- 4.8
  | subjectMissing
  | subjectNotObjects
  | subjectNoClaims
  -- 4.9
  | validFromInvalid
  | validUntilInvalid
  | validityOrder
  -- 4.10
  | statusNotObjects
  | statusTypeMissing
  -- 4.11
  | schemaNotObjects
  | schemaTypeMissing
  | schemaIdInvalid
  -- 6
  | singleValueExpected
  -- 4.13
  | presentationCredentialNotObject
  | presentationCredentialNotSecured
  | holderInvalid
  | selfAssertedHolderMissing
  | envelopedContextMissing
  | envelopedContextTerms
  | envelopedIdNotDataUrl
  | envelopedTypeInvalid
  -- 5.3
  | relatedResourceNotObjects
  | relatedResourceIdMissing
  | relatedResourceIdNotUnique
  | relatedResourceMediaTypeInvalid
  | relatedResourceNoDigest
  | relatedResourceDigestInvalid
  -- 5.4
  | refreshNotObjects
  | refreshTypeMissing
  -- 5.5
  | termsNotObjects
  | termsTypeMissing
  -- 5.6
  | evidenceNotObjects
  | evidenceTypeMissing
  -- 5.10
  | reservedTypeMissing
  deriving Repr, BEq

/-- The section of the specification that states the requirement. -/
def Req.section : Req → String
  | .documentNotObject | .neitherCredentialNorPresentation | .notSecured => "1.3"
  | .notCompactedJsonLd => "6.1"
  | .contextMissing | .contextShape | .contextFirstNotBase | .contextItemInvalid
  | .contextItemNotProcessable | .contextDuplicate => "4.3"
  | .undefinedTermsContextMissing | .protectedTermRedefined => "5.2"
  | .idNotUrl => "4.4"
  | .typeMissing | .typeInvalid | .typeMissingVerifiableCredential => "4.5"
  | .nameInvalid | .descriptionInvalid => "4.6"
  | .langValueMissingValue | .langValueExtraKey | .langValueDirectionInvalid => "11.1"
  | .issuerMissing | .issuerInvalid => "4.7"
  | .subjectMissing | .subjectNotObjects | .subjectNoClaims => "4.8"
  | .validFromInvalid | .validUntilInvalid | .validityOrder => "4.9"
  | .statusNotObjects | .statusTypeMissing => "4.10"
  | .schemaNotObjects | .schemaTypeMissing | .schemaIdInvalid => "4.11"
  | .singleValueExpected => "6"
  | .presentationCredentialNotObject | .presentationCredentialNotSecured | .holderInvalid
  | .selfAssertedHolderMissing | .envelopedContextMissing | .envelopedContextTerms
  | .envelopedIdNotDataUrl | .envelopedTypeInvalid => "4.13"
  | .relatedResourceNotObjects | .relatedResourceIdMissing | .relatedResourceIdNotUnique
  | .relatedResourceMediaTypeInvalid | .relatedResourceNoDigest
  | .relatedResourceDigestInvalid => "5.3"
  | .refreshNotObjects | .refreshTypeMissing => "5.4"
  | .termsNotObjects | .termsTypeMissing => "5.5"
  | .evidenceNotObjects | .evidenceTypeMissing => "5.6"
  | .reservedTypeMissing => "5.10"

/-- The normative sentence (shortened quotation). -/
def Req.quote : Req → String
  | .documentNotObject => "A conforming document is a compacted JSON-LD document"
  | .notCompactedJsonLd => "JSON-LD compacted document form MUST be used"
  | .neitherCredentialNorPresentation =>
      "A conforming document MUST be either a verifiable credential ... or a verifiable presentation"
  | .notSecured => "A conforming document MUST be secured by at least one securing mechanism"
  | .contextMissing => "Verifiable credentials and verifiable presentations MUST include a @context property"
  | .contextShape => "The value of the @context property MUST be an ordered set"
  | .contextFirstNotBase => "the first item is a URL with the value https://www.w3.org/ns/credentials/v2"
  | .contextItemInvalid => "Subsequent items in the ordered set MUST be composed of any combination of URLs and objects"
  | .contextItemNotProcessable => "each is processable as a JSON-LD Context"
  | .contextDuplicate => "ordered set (no repeated item)"
  | .undefinedTermsContextMissing =>
      "it MUST include the https://www.w3.org/ns/credentials/undefined-terms/v2 as the last value in the @context property"
  | .protectedTermRedefined =>
      "compliant JSON-LD-based processors produce an error when a JSON-LD context redefines any term"
  | .idNotUrl => "If present, id property's value MUST be a single URL"
  | .typeMissing => "Verifiable credentials and verifiable presentations MUST contain a type property"
  | .typeInvalid => "The value of the type property MUST be one or more terms and absolute URL strings"
  | .typeMissingVerifiableCredential => "Verifiable credential object: VerifiableCredential and, optionally, a more specific type"
  | .nameInvalid => "If present, the value of the name property MUST be a string or a language value object"
  | .descriptionInvalid => "If present, the value of the description property MUST be a string or a language value object"
  | .langValueMissingValue => "the object MUST contain a @value property whose value is a string"
  | .langValueExtraKey => "The language value object MUST NOT include any other keys beyond @value, @language, and @direction"
  | .langValueDirectionInvalid => "MAY contain a @direction property whose value is a base direction string"
  | .issuerMissing => "A verifiable credential MUST have an issuer property"
  | .issuerInvalid => "The value of the issuer property MUST be either a URL or an object containing an id property whose value is a URL"
  | .subjectMissing => "A verifiable credential MUST contain a credentialSubject property"
  | .subjectNotObjects => "The value of the credentialSubject property is a set of objects"
  | .subjectNoClaims => "each object MUST be the subject of one or more claims"
  | .validFromInvalid => "the value of the validFrom property MUST be a dateTimeStamp string value"
  | .validUntilInvalid => "the value of the validUntil property MUST be a dateTimeStamp string value"
  | .validityOrder => "the validFrom value MUST express a point in time that is temporally the same or earlier than the point in time expressed by the validUntil value"
  | .statusNotObjects => "the value associated with the credentialStatus property is a single object or a set of one or more objects"
  | .statusTypeMissing => "The type property is REQUIRED"
  | .schemaNotObjects => "The value of the credentialSchema property MUST be one or more data schemas"
  | .schemaTypeMissing => "Each credentialSchema MUST specify its type"
  | .schemaIdInvalid => "and an id property that MUST be a URL identifying the schema file"
  | .singleValueExpected => "the following properties are represented as a single value: id, issuer, validFrom/validUntil"
  | .presentationCredentialNotObject => "the values MUST NOT be non-object values such as numbers, strings, or URLs"
  | .presentationCredentialNotSecured => "These objects ... MUST express information that is secured using a securing mechanism"
  | .holderInvalid => "If present, the value MUST be either a URL or an object containing an id property"
  | .selfAssertedHolderMissing => "A verifiable presentation that includes a self-asserted verifiable credential, which is secured only using the same mechanism as the verifiable presentation, MUST include a holder property"
  | .envelopedContextMissing => "The @context property of the object MUST be present"
  | .envelopedContextTerms => "include a context ... that defines at least the id, type, and EnvelopedVerifiableCredential terms"
  | .envelopedIdNotDataUrl => "The id value of the object MUST be a data: URL"
  | .envelopedTypeInvalid => "The type value of the object MUST be EnvelopedVerifiableCredential"
  | .relatedResourceNotObjects => "The value of the relatedResource property MUST be one or more objects"
  | .relatedResourceIdMissing => "The identifier for the resource is REQUIRED and conforms to the format defined in Section 4.4"
  | .relatedResourceIdNotUnique => "The value MUST be unique among the list of related resource objects"
  | .relatedResourceMediaTypeInvalid => "mediaType: An OPTIONAL valid media type as listed in the IANA Media Types registry"
  | .relatedResourceNoDigest => "Each object associated with relatedResource MUST contain at least a digestSRI or a digestMultibase value"
  | .relatedResourceDigestInvalid => "digestSRI: ... as defined by the hash-expression ABNF grammar"
  | .refreshNotObjects => "The value of the refreshService property MUST be one or more refresh services"
  | .refreshTypeMissing => "Each refreshService value MUST specify its type"
  | .termsNotObjects => "The value of the termsOfUse property MUST specify one or more terms of use policies"
  | .termsTypeMissing => "Each termsOfUse value MUST specify its type"
  | .evidenceNotObjects => "the value of the evidence property MUST be either a single object or a set of one or more objects"
  | .evidenceTypeMissing => "The type property is REQUIRED"
  | .reservedTypeMissing => "implementations MUST specify a type property in the value associated with the reserved property"

/-- Every constructor, for coverage statements. -/
def Req.all : List Req :=
  [ .documentNotObject, .notCompactedJsonLd, .neitherCredentialNorPresentation, .notSecured,
    .contextMissing, .contextShape, .contextFirstNotBase, .contextItemInvalid,
    .contextItemNotProcessable, .contextDuplicate, .undefinedTermsContextMissing,
    .protectedTermRedefined, .idNotUrl, .typeMissing, .typeInvalid,
    .typeMissingVerifiableCredential, .nameInvalid, .descriptionInvalid, .langValueMissingValue,
    .langValueExtraKey, .langValueDirectionInvalid, .issuerMissing, .issuerInvalid,
    .subjectMissing, .subjectNotObjects, .subjectNoClaims, .validFromInvalid,
    .validUntilInvalid, .validityOrder, .statusNotObjects, .statusTypeMissing,
    .schemaNotObjects, .schemaTypeMissing, .schemaIdInvalid, .singleValueExpected,
    .presentationCredentialNotObject, .presentationCredentialNotSecured, .holderInvalid,
    .selfAssertedHolderMissing, .envelopedContextMissing, .envelopedContextTerms,
    .envelopedIdNotDataUrl, .envelopedTypeInvalid, .relatedResourceNotObjects,
    .relatedResourceIdMissing, .relatedResourceIdNotUnique, .relatedResourceMediaTypeInvalid,
    .relatedResourceNoDigest, .relatedResourceDigestInvalid, .refreshNotObjects,
    .refreshTypeMissing, .termsNotObjects, .termsTypeMissing, .evidenceNotObjects,
    .evidenceTypeMissing, .reservedTypeMissing ]

/-- A violated requirement and the path (property names, array indices as numerals) of the
offending value: what the `MALFORMED_VALUE_ERROR` of section 7.2 reports. -/
structure Violation where
  req : Req
  path : List String
  deriving Repr, BEq

/-- `SHOULD`-level advice (reported, never an error). -/
inductive Warn where
  | typeNotSpecific        -- 4.5 "SHOULD specify ... additional, more narrow types"
  | languageMissing        -- 11.2 "language ... SHOULD be provided"
  | languageTagMalformed   -- 11.1 "SHOULD contain ... well-formed Language-Tag"
  | usesVocab              -- 5.2 "SHOULD NOT use the @vocab feature in production"
  | inlineContext          -- 6.1 "urged to not use ... in-line declaration"
  | fullUrlTerm            -- 6.1 "Use of full URLs for JSON-LD terms and types"
  | digestWeak             -- 5.3 "sha384 SHOULD be considered the minimum strength"
  | reservedPropertyUsed   -- 5.10 "SHOULD NOT use these properties without a publicly disclosed specification"
  | timeWithoutOffset      -- 5.8 "SHOULD be specified in dateTimeStamp format"
  | examplesContext        -- 4.3 "Implementations are expected to not use this URL for any other purpose"
  | contextOverride        -- 6.1 "Use of JSON-LD contexts that override declarations in previous contexts, such as resetting @vocab"
  deriving Repr, BEq

structure Finding where
  warn : Warn
  path : List String
  deriving Repr, BEq

/-! ## Helpers -/

/-- A decimal numeral for array indices in paths (structural, so that `decide` can evaluate it). -/
def numStr (n : Nat) : String := String.ofList (Nat.toDigits 10 n)

private def V (r : Req) (p : List String) : Violation := ⟨r, p⟩

/-- A JSON string value, or a non-empty array of strings. -/
def typeStrings : Option Json → Option (List String)
  | some (.str s) => some [s]
  | some (.arr xs) =>
    if xs.isEmpty then none
    else xs.mapM (fun x => match x with | .str s => some s | _ => none)
  | _ => none

/-- `VerifiableCredential`, as term or full IRI. -/
def isVCType (s : String) : Bool := s == "VerifiableCredential" || s == credNs ++ "VerifiableCredential"
def isVPType (s : String) : Bool := s == "VerifiablePresentation" || s == credNs ++ "VerifiablePresentation"
def isEnvCType (s : String) : Bool :=
  s == "EnvelopedVerifiableCredential" || s == credNs ++ "EnvelopedVerifiableCredential"
def isEnvPType (s : String) : Bool :=
  s == "EnvelopedVerifiablePresentation" || s == credNs ++ "EnvelopedVerifiablePresentation"

/-- The types of an object (empty when the `type` value is missing or malformed). -/
def typesOf (j : Json) : List String := (typeStrings (j.get? "type")).getD []

/-- A set of objects in the JSON-LD sense: one object, or a non-empty array of objects. -/
def objSet : Json → Option (List Json)
  | j@(.obj _) => some [j]
  | .arr xs => if !xs.isEmpty && xs.all Json.isObj then some xs else none
  | _ => none

/-- The terms in force for a document: what its `@context` items define.  The terms of the base
context are always included: its absence from the first position is reported by
`checkContext` and must not cascade into further errors. -/
structure Scope where
  known : List String
  /-- every term counts as defined (an `@vocab` context or an unknown context) -/
  covered : Bool

def scopeOf (env : Env) (j : Json) : Scope :=
  match j.get? "@context" with
  | none => ⟨allBaseTermNamesLit, false⟩
  | some c =>
    (c.items).foldl (fun (sc : Scope) it =>
      match it with
      | .str u =>
        (match env.contextInfo u with
         | some ci => ⟨sc.known ++ ci.terms, sc.covered || ci.vocab⟩
         | none => ⟨sc.known, true⟩)
      | .obj kvs =>
        ⟨sc.known ++ (kvs.map (·.1)).filter (fun k => !startsWith k "@"),
         sc.covered || kvs.any (fun p => p.1 == "@vocab")⟩
      | _ => sc) ⟨allBaseTermNamesLit, false⟩

def Scope.accepts (env : Env) (sc : Scope) (s : String) : Bool :=
  sc.covered || env.isUrl s || sc.known.contains s

/-- Section 4.5: "The value of the type property MUST be one or more terms and absolute URL
strings."  `missing` is the requirement for an absent `type`. -/
def checkType (env : Env) (sc : Scope) (missing : Req) (o : Json) (p : List String) : List Violation :=
  match o.get? "type" with
  | none => [V missing p]
  | some t =>
    match typeStrings (some t) with
    | none => [V .typeInvalid (p ++ ["type"])]
    | some ss => if ss.all (sc.accepts env) then [] else [V .typeInvalid (p ++ ["type"])]

/-- Section 4.4: an `id`, if present, is a single URL. -/
def checkId (env : Env) (o : Json) (p : List String) : List Violation :=
  match o.get? "id" with
  | none => []
  | some (.str s) => if env.isUrl s then [] else [V .idNotUrl (p ++ ["id"])]
  | some _ => [V .idNotUrl (p ++ ["id"])]

/-- Section 6: these properties "are represented as a single value". -/
def checkSingle (o : Json) (key : String) (p : List String) : List Violation :=
  match o.get? key with
  | some (.arr _) => [V .singleValueExpected (p ++ [key])]
  | _ => []

/-- Object-valued extension points (status, schema, refresh, terms, evidence, reserved):
a non-empty set of objects, each with a `type`, an `id` that is a URL if present. -/
def checkObjects (env : Env) (sc : Scope) (key : String) (notObjects missingType : Req)
    (o : Json) (p : List String) : List Violation :=
  match o.get? key with
  | none => []
  | some v =>
    match objSet v with
    | none => [V notObjects (p ++ [key])]
    | some xs =>
      (xs.zipIdx.flatMap fun (x, i) =>
        let q := p ++ [key] ++ (if v.isArr then [numStr i] else [])
        checkType env sc missingType x q ++ checkId env x q)

/-! ## Contexts (4.3, 5.2, B.1) -/

/-- Section 4.3. -/
def checkContext (env : Env) (j : Json) (p : List String) : List Violation :=
  match j.get? "@context" with
  | none => [V .contextMissing (p ++ ["@context"])]
  | some c =>
    let q := p ++ ["@context"]
    match c with
    | .str _ | .arr _ =>
      if c.isStr && !env.contextStringIsSet then [V .contextShape q] else
      let its := c.items
      let first :=
        match its with
        | .str u :: _ => if u == baseContextUrl then [] else [V .contextFirstNotBase q]
        | _ => [V .contextFirstNotBase q]
      let each := its.zipIdx.flatMap (fun (it, i) =>
        match it with
        | .str u => if env.isUrl u then [] else [V .contextItemInvalid (q ++ [numStr i])]
        | .obj _ =>
          (if env.contextProcessable it then [] else [V .contextItemNotProcessable (q ++ [numStr i])])
          ++ (if (protectedRedefinitions it).isEmpty then [] else [V .protectedTermRedefined (q ++ [numStr i])])
        | _ => [V .contextItemInvalid (q ++ [numStr i])])
      let dedup := its.foldl (fun (acc : List Json) x => if acc.any (Json.eqF 12 x) then acc else acc ++ [x]) []
      let dup := if dedup.length == its.length then [] else [V .contextDuplicate q]
      -- 5.2: the keys that the contexts in force do not define (JSON-LD scoping, `TermScope`)
      let undef := undefinedTerms env.contextInfo j
      let lastOk := match its.getLast? with | some (.str u) => u == undefinedTermsContextUrl | _ => false
      let und := if undef.isEmpty || lastOk then []
                 else [V .undefinedTermsContextMissing q]
      first ++ each ++ dup ++ und
    | _ => [V .contextShape q]

/-! ## Names and descriptions (4.6, 11.1) -/

/-- Section 11.1: a language value object. -/
def checkLangValue (o : Json) (p : List String) : List Violation :=
  (match o.get? "@value" with
   | some (.str _) => []
   | _ => [V .langValueMissingValue (p ++ ["@value"])])
  ++ (if o.keys.all (fun k => k == "@value" || k == "@language" || k == "@direction") then []
      else [V .langValueExtraKey p])
  ++ (match o.get? "@direction" with
      | none | some .null => []
      | some (.str d) => if d == "ltr" || d == "rtl" then [] else [V .langValueDirectionInvalid (p ++ ["@direction"])]
      | some _ => [V .langValueDirectionInvalid (p ++ ["@direction"])])

/-- Sections 4.6 and 11.1: a string or a language value object; an array of those is accepted
(Example 39; see Observations). -/
def checkLangString (req : Req) (key : String) (o : Json) (p : List String) : List Violation :=
  match o.get? key with
  | none => []
  | some (.str _) => []
  | some v@(.obj _) => checkLangValue v (p ++ [key])
  | some (.arr xs) =>
    if xs.isEmpty then [V req (p ++ [key])]
    else xs.zipIdx.flatMap (fun (x, i) =>
      match x with
      | .str _ => []
      | .obj _ => checkLangValue x (p ++ [key, numStr i])
      | _ => [V req (p ++ [key, numStr i])])
  | some _ => [V req (p ++ [key])]

/-! ## Issuer, subject, validity (4.7, 4.8, 4.9) -/

/-- Section 4.7. -/
def checkIssuer (env : Env) (j : Json) (p : List String) : List Violation :=
  match j.get? "issuer" with
  | none => [V .issuerMissing (p ++ ["issuer"])]
  | some (.str s) => if env.isUrl s then [] else [V .issuerInvalid (p ++ ["issuer"])]
  | some o@(.obj _) =>
    (match o.get? "id" with
     | some (.str s) => if env.isUrl s then [] else [V .issuerInvalid (p ++ ["issuer", "id"])]
     | _ => [V .issuerInvalid (p ++ ["issuer"])])
  | some (.arr _) => [V .singleValueExpected (p ++ ["issuer"])]
  | some _ => [V .issuerInvalid (p ++ ["issuer"])]

/-- Section 4.8. A subject object is the subject of a claim when it has a property other
than `id` (the type counts as a claim). -/
def checkSubject (env : Env) (j : Json) (p : List String) : List Violation :=
  match j.get? "credentialSubject" with
  | none => [V .subjectMissing (p ++ ["credentialSubject"])]
  | some v =>
    match objSet v with
    | none => [V .subjectNotObjects (p ++ ["credentialSubject"])]
    | some xs =>
      xs.zipIdx.flatMap (fun (x, i) =>
        let q := p ++ ["credentialSubject"] ++ (if v.isArr then [numStr i] else [])
        checkId env x q ++ (if x.keys.any (fun k => k != "id") then [] else [V .subjectNoClaims q]))

/-- Section 4.9. -/
def checkValidity (j : Json) (p : List String) : List Violation :=
  let one (key : String) (r : Req) : List Violation :=
    match j.get? key with
    | none => []
    | some (.str s) => if isDateTimeStamp s then [] else [V r (p ++ [key])]
    | some (.arr _) => [V .singleValueExpected (p ++ [key])]
    | some _ => [V r (p ++ [key])]
  let order :=
    match j.get? "validFrom", j.get? "validUntil" with
    | some (.str a), some (.str b) =>
      if isDateTimeStamp a && isDateTimeStamp b then
        (match temporallyLe a b with
         | some false => [V .validityOrder (p ++ ["validFrom"])]
         | _ => [])
      else []
    | _, _ => []
  one "validFrom" .validFromInvalid ++ one "validUntil" .validUntilInvalid ++ order

/-- Section 4.9 (Note): without `validFrom`/`validUntil` the credential is valid indefinitely;
otherwise it is valid at `t` when `validFrom <= t <= validUntil` on the timeline. -/
def validAt (j : Json) (t : Instant) : Bool :=
  let lower := match j.get? "validFrom" with
    | some (.str s) => match parseDateTime s with | some d => d.toInstant.le t | none => false
    | _ => true
  let upper := match j.get? "validUntil" with
    | some (.str s) => match parseDateTime s with | some d => t.le d.toInstant | none => false
    | _ => true
  lower && upper

/-! ## Related resources (5.3) -/

/-- Section 5.3. -/
def checkRelatedResource (env : Env) (j : Json) (p : List String) : List Violation :=
  match j.get? "relatedResource" with
  | none => []
  | some v =>
    match objSet v with
    | none => [V .relatedResourceNotObjects (p ++ ["relatedResource"])]
    | some xs =>
      let ids := xs.filterMap (fun x => (x.get? "id").bind Json.asStr?)
      let uniq := if ids.eraseDups.length == ids.length then [] else [V .relatedResourceIdNotUnique (p ++ ["relatedResource"])]
      uniq ++ xs.zipIdx.flatMap (fun (x, i) =>
        let q := p ++ ["relatedResource"] ++ (if v.isArr then [numStr i] else [])
        (match x.get? "id" with
         | some (.str s) => if env.isUrl s then [] else [V .relatedResourceIdMissing (q ++ ["id"])]
         | _ => [V .relatedResourceIdMissing (q ++ ["id"])])
        ++ (match x.get? "mediaType" with
            | none => []
            | some (.str s) => if env.isMediaType s then [] else [V .relatedResourceMediaTypeInvalid (q ++ ["mediaType"])]
            | some _ => [V .relatedResourceMediaTypeInvalid (q ++ ["mediaType"])])
        ++ (if x.has "digestSRI" || x.has "digestMultibase" then [] else [V .relatedResourceNoDigest q])
        ++ (match x.get? "digestSRI" with
            | none => []
            | some d =>
              d.items.flatMap (fun e => match e with
                | .str s => if (parseSriString s).isSome then [] else [V .relatedResourceDigestInvalid (q ++ ["digestSRI"])]
                | _ => [V .relatedResourceDigestInvalid (q ++ ["digestSRI"])]))
        ++ (match x.get? "digestMultibase" with
            | none => []
            | some d =>
              d.items.flatMap (fun e => match e with
                | .str s => if env.isDigestMultibase s then [] else [V .relatedResourceDigestInvalid (q ++ ["digestMultibase"])]
                | _ => [V .relatedResourceDigestInvalid (q ++ ["digestMultibase"])])))

/-! ## Verifiable credentials (4.2) -/

/-- Section 4.2, the properties defined for a verifiable credential (the property named
`status` in the list is `credentialStatus` in the context; see Observations). -/
def vcProperties : List String :=
  ["@context", "id", "type", "name", "description", "issuer", "credentialSubject", "validFrom",
   "validUntil", "credentialStatus", "credentialSchema", "refreshService", "termsOfUse",
   "evidence", "relatedResource", "confidenceMethod", "renderMethod", "proof"]

/-- All requirements of the specification that apply to the properties of a verifiable
credential object (also used for credentials inside a presentation).  Whether the credential
is secured is checked separately (`checkSecured`). -/
def checkVC (env : Env) (j : Json) (p : List String := []) : List Violation :=
  let sc := scopeOf env j
  checkContext env j p
  ++ checkId env j p ++ checkSingle j "id" p
  ++ (checkType env sc .typeMissing j p
      ++ (if (typesOf j).any isVCType || !(j.has "type") then [] else [V .typeMissingVerifiableCredential (p ++ ["type"])]))
  ++ checkLangString .nameInvalid "name" j p
  ++ checkLangString .descriptionInvalid "description" j p
  ++ checkIssuer env j p
  ++ checkSubject env j p
  ++ checkValidity j p
  ++ checkObjects env sc "credentialStatus" .statusNotObjects .statusTypeMissing j p
  ++ (match j.get? "credentialSchema" with
      | none => []
      | some v =>
        match objSet v with
        | none => [V .schemaNotObjects (p ++ ["credentialSchema"])]
        | some xs => xs.zipIdx.flatMap (fun (x, i) =>
            let q := p ++ ["credentialSchema"] ++ (if v.isArr then [numStr i] else [])
            checkType env sc .schemaTypeMissing x q
            ++ (match x.get? "id" with
                | some (.str s) => if env.isUrl s then [] else [V .schemaIdInvalid (q ++ ["id"])]
                | _ => [V .schemaIdInvalid (q ++ ["id"])])))
  ++ checkObjects env sc "refreshService" .refreshNotObjects .refreshTypeMissing j p
  ++ checkObjects env sc "termsOfUse" .termsNotObjects .termsTypeMissing j p
  ++ checkObjects env sc "evidence" .evidenceNotObjects .evidenceTypeMissing j p
  ++ checkObjects env sc "confidenceMethod" .reservedTypeMissing .reservedTypeMissing j p
  ++ checkObjects env sc "renderMethod" .reservedTypeMissing .reservedTypeMissing j p
  ++ checkRelatedResource env j p

/-! ## Enveloped credentials and presentations, presentations (4.13) -/

/-- Section 4.13, `EnvelopedVerifiableCredential` / `EnvelopedVerifiablePresentation`:
`@context` present and defining `id`, `type` and the type term; `id` a `data:` URL; `type` the
enveloped type. -/
def checkEnveloped (env : Env) (isPresentation : Bool) (o : Json) (p : List String) : List Violation :=
  let tyTerm := if isPresentation then "EnvelopedVerifiablePresentation" else "EnvelopedVerifiableCredential"
  let ctx :=
    match o.get? "@context" with
    | none => [V .envelopedContextMissing (p ++ ["@context"])]
    | some c =>
      let defines : Bool := c.items.any (fun it =>
        match it with
        | .str u => (match env.contextInfo u with
                     | some ci => ["id", "type", tyTerm].all ci.terms.contains
                     | none => false)
        | .obj kvs => ["id", "type", tyTerm].all (fun t => kvs.any (fun q => q.1 == t))
        | _ => false)
      if defines then [] else [V .envelopedContextTerms (p ++ ["@context"])]
  let id :=
    match o.get? "id" with
    | some (.str s) => if env.isDataUrl s then [] else [V .envelopedIdNotDataUrl (p ++ ["id"])]
    | _ => [V .envelopedIdNotDataUrl (p ++ ["id"])]
  let ty :=
    match o.get? "type" with
    | some (.str s) => if s == tyTerm then [] else [V .envelopedTypeInvalid (p ++ ["type"])]
    | some (.arr [.str s]) => if s == tyTerm then [] else [V .envelopedTypeInvalid (p ++ ["type"])]
    | _ => [V .envelopedTypeInvalid (p ++ ["type"])]
  ctx ++ id ++ ty

/-- The embedded-proof form of securing (section 4.12): a `proof` property whose value is an
object or a non-empty set of objects. -/
def isEmbeddedSecured (j : Json) : Bool :=
  match j.get? "proof" with
  | some v => (objSet v).isSome
  | none => false

/-- Section 4.13 for the `holder` property. -/
def checkHolder (env : Env) (j : Json) (p : List String) : List Violation :=
  match j.get? "holder" with
  | none => []
  | some (.str s) => if env.isUrl s then [] else [V .holderInvalid (p ++ ["holder"])]
  | some o@(.obj _) =>
    (match o.get? "id" with
     | some (.str s) => if env.isUrl s then [] else [V .holderInvalid (p ++ ["holder", "id"])]
     | _ => [V .holderInvalid (p ++ ["holder"])])
  | some _ => [V .holderInvalid (p ++ ["holder"])]

/-- The values of `verifiableCredential` of a presentation. -/
def checkEmbedded (env : Env) (vp : Json) (p : List String) : List Violation :=
  match vp.get? "verifiableCredential" with
  | none => []
  | some v =>
    let xs := v.items
    if v.isArr && xs.isEmpty then [V .presentationCredentialNotObject (p ++ ["verifiableCredential"])]
    else
      xs.zipIdx.flatMap (fun (x, i) =>
        let q := p ++ ["verifiableCredential"] ++ (if v.isArr then [numStr i] else [])
        match x with
        | .obj _ =>
          if (typesOf x).any isEnvCType then checkEnveloped env false x q
          else
            checkVC env x q
            ++ (if isEmbeddedSecured x || isEmbeddedSecured vp || env.outerSecured then [] else [V .presentationCredentialNotSecured q])
            -- repair of the circular 4.13 rule (Observation 7, review NAP-50): a credential
            -- without its own proof is secured only by the presentation's mechanism; the
            -- presentation must then name its holder.  The literal rule is
            -- `literalSelfAssertedHolderViolated` below, which can never fire.
            ++ (if isEmbeddedSecured x || vp.has "holder" then [] else [V .selfAssertedHolderMissing q])
        | _ => [V .presentationCredentialNotObject q])

/-- Section 4.13, verbatim: "A verifiable credential in a verifiable presentation is considered
self-asserted when the value of the issuer property of the verifiable credential is identical to
the value of the holder property of the verifiable presentation." -/
def selfAssertedIn (vp x : Json) : Bool :=
  match x.get? "issuer", vp.get? "holder" with
  | some a, some b => Json.eqF 8 a b
  | _, _ => false

/-- Section 4.13, verbatim: "A verifiable presentation that includes a self-asserted verifiable
credential, which is secured only using the same mechanism as the verifiable presentation, MUST
include a holder property."  "Secured only using the same mechanism" is read as: the credential
carries no proof of its own.  `true` = the literal requirement is violated. -/
def literalSelfAssertedHolderViolated (vp : Json) : Bool :=
  (match vp.get? "verifiableCredential" with
   | some v => v.items.any (fun x => selfAssertedIn vp x && !isEmbeddedSecured x)
   | none => false)
  && !(vp.has "holder")

/-- All requirements that apply to a verifiable presentation object (section 4.13, 5.5). -/
def checkVP (env : Env) (j : Json) (p : List String := []) : List Violation :=
  let sc := scopeOf env j
  checkContext env j p
  ++ checkId env j p ++ checkSingle j "id" p
  ++ checkType env sc .typeMissing j p
  ++ checkHolder env j p
  ++ checkEmbedded env j p
  ++ checkObjects env sc "termsOfUse" .termsNotObjects .termsTypeMissing j p
  ++ checkObjects env sc "refreshService" .refreshNotObjects .refreshTypeMissing j p

/-- Sections 1.3 and 4.13: every requirement on a document as such.  "A conforming document
MUST be either a verifiable credential with a media type of application/vc or a verifiable
presentation with a media type of application/vp": the top-level `type` contains
`VerifiableCredential` or `VerifiablePresentation`.  Completion pass (review NAP-51): an object of
type `EnvelopedVerifiableCredential` / `EnvelopedVerifiablePresentation` (Example 19) is not a
conforming document by itself; its own 4.13 requirements are `checkEnvelopedObject`. -/
def checkDocument (env : Env) (j : Json) : List Violation :=
  if !j.isObj then [V .documentNotObject []]
  else
    (if env.isCompacted j then [] else [V .notCompactedJsonLd []])
    ++ (let ts := typesOf j
        let isVC := ts.any isVCType
        let isVP := ts.any isVPType
        if !(j.has "type") then checkContext env j [] ++ [V .typeMissing ["type"]]
        else if !(isVC || isVP) then [V .neitherCredentialNorPresentation ["type"]]
        else (if isVC then checkVC env j else [])
          ++ (if isVP then checkVP env j else []))

/-- Section 4.13: the requirements on an `EnvelopedVerifiableCredential` or
`EnvelopedVerifiablePresentation` object standing on its own (Example 19), chosen by its type. -/
def checkEnvelopedObject (env : Env) (j : Json) : List Violation :=
  checkEnveloped env ((typesOf j).any isEnvPType) j []

/-- Sections 1.3 and 4.12: a conforming document is secured by at least one securing
mechanism: an embedded proof, or an envelope verified by the mechanism (`externally`). -/
def checkSecured (externally : Bool) (j : Json) : List Violation :=
  if isEmbeddedSecured j || externally then [] else [V .notSecured ["proof"]]

/-- Section 5.2 (Semantic Interoperability): "New terms MUST define a new URL for each term" and
"This context MUST map each term to its corresponding URL".  The terms of an extension context
(an object) that are not mapped to a URL (nor to a keyword). -/
def extensionTermsWithoutUrl (env : Env) (ctx : Json) : List String :=
  ((TermDef.readContext 6 ctx).filter (fun d => !(startsWith d.iri "@") && !env.isUrl d.iri)).map (·.term)

/-- Section 1.3: "A conforming document is a compacted JSON-LD document that complies with all
of the relevant MUST statements". -/
def Conforming (env : Env) (j : Json) : Prop := checkDocument env j = []

instance (env : Env) (j : Json) : Decidable (Conforming env j) := by
  unfold Conforming; infer_instance

/-- Section 1.3: a conforming document that is secured (the sense of "verifiable credential"
or "verifiable presentation" as media types `application/vc` and `application/vp`). -/
def ConformingSecured (env : Env) (externally : Bool) (j : Json) : Prop :=
  checkDocument env j = [] ∧ checkSecured externally j = []

/-! ## Advice (SHOULD) -/

/-- Section 4.5, 5.2, 6.1, 5.8, 5.10, 11.2: advice that does not make a document
non-conforming. -/
def checkWarnings (env : Env) (j : Json) : List Finding :=
  let ts := typesOf j
  (if ts.length == 1 && (ts.any isVCType || ts.any isVPType) then [⟨.typeNotSpecific, ["type"]⟩] else [])
  ++ (match j.get? "@context" with
      | some c => c.items.zipIdx.flatMap (fun (it, i) =>
          match it with
          | .obj kvs =>
            ⟨.inlineContext, ["@context", numStr i]⟩ ::
              (if kvs.any (fun q => q.1 == "@vocab" || q.1 == "@base") then [⟨.usesVocab, ["@context", numStr i]⟩] else [])
          | .str u => if u == undefinedTermsContextUrl then [⟨.usesVocab, ["@context", numStr i]⟩] else []
          | _ => [])
      | none => [])
  ++ (["validFrom", "validUntil"].flatMap (fun k =>
        match j.get? k with
        | some (.str s) => if (parseDateTime s).isSome && !matchesDateTimeStampRegex s then [⟨.timeWithoutOffset, [k]⟩] else []
        | _ => []))
  ++ (["confidenceMethod", "renderMethod"].flatMap (fun k => if j.has k then [⟨.reservedPropertyUsed, [k]⟩] else []))
  ++ (match j.get? "@context" with
      | some c =>
        (if c.items.any (fun it => it.isStr && it.asStr? == some examplesContextUrl) then [⟨Warn.examplesContext, ["@context"]⟩] else [])
        ++ (let vocabSetters := c.items.filter (fun it =>
                match it with
                | .obj kvs => kvs.any (fun q => q.1 == "@vocab")
                | .str u => u == undefinedTermsContextUrl || u == examplesContextUrl
                | _ => false)
            if Nat.blt 1 vocabSetters.length then [⟨Warn.contextOverride, ["@context"]⟩] else [])
      | none => [])
  ++ ((fullUrlTerms j).map (fun t => ⟨Warn.fullUrlTerm, [t]⟩))
  ++ ((match j.get? "relatedResource" with
       | some v => (v.items.flatMap (fun x => match x.get? "digestSRI" with
           | some d => d.items.flatMap (fun e => match e with
               | .str s => (match parseSriString s with
                           | some l => if l.any (fun q => q.1 == "sha256") then [⟨Warn.digestWeak, ["relatedResource"]⟩] else []
                           | none => [])
               | _ => [])
           | none => []))
       | none => []))
  ++ ((match j.get? "name" with | some (.obj _) => checkLangWarn (j.get? "name").get! ["name"] | _ => [])
      ++ (match j.get? "description" with | some (.obj _) => checkLangWarn (j.get? "description").get! ["description"] | _ => []))
where
  checkLangWarn (o : Json) (p : List String) : List Finding :=
    (match o.get? "@language" with
     | none => [⟨.languageMissing, p⟩]
     | some (.str s) => if env.isLangTag s then [] else [⟨.languageTagMalformed, p⟩]
     | some _ => [⟨.languageTagMalformed, p⟩])

end Owl2Verify.SemWeb.Full.VerifiableCredentials
