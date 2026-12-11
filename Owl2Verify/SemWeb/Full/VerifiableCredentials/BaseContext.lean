import Owl2Verify.SemWeb.Full.VerifiableCredentials.Basic

/-!
# Verifiable Credentials Data Model v2.0: the base context (appendix B.1)

The file `https://www.w3.org/ns/credentials/v2` as a `Json` value (generated from the file
whose SHA-256 digest is the one stated in B.1, checked at the time of writing), a reader that
turns it into a table of term definitions, and the facts about it that the specification
states or relies on: which terms exist, which are `@protected`, which are scoped to a type.
-/

namespace Owl2Verify.SemWeb.Full.VerifiableCredentials

/-- B.1: "the hexadecimal encoded SHA2-256 digest value of the base context file". -/
def baseContextDigest : String :=
  "59955ced6697d61e03f2b2556febe5308ab16842846f5b586d7f1f7adec92734"

/-- The base context URL (section 4.3: the first item of every `@context`). -/
def baseContextUrl : String := "https://www.w3.org/ns/credentials/v2"

/-- Section 5.2: the context that must be the last item when not all terms are defined. -/
def undefinedTermsContextUrl : String := "https://www.w3.org/ns/credentials/undefined-terms/v2"

/-- Section 4.1 / 4.3: the example context (not to be used in production). -/
def examplesContextUrl : String := "https://www.w3.org/ns/credentials/examples/v2"

/-- Appendix B.1, the file `https://www.w3.org/ns/credentials/v2` (data, verbatim). -/
def baseContextJson : Json :=
  .obj [
    ("@context", .obj [
      ("@protected", .bool true),
      ("id", .str "@id"),
      ("type", .str "@type"),
      ("description", .str "https://schema.org/description"),
      ("digestMultibase", .obj [
        ("@id", .str "https://w3id.org/security#digestMultibase"),
        ("@type", .str "https://w3id.org/security#multibase")]),
      ("digestSRI", .obj [
        ("@id", .str "https://www.w3.org/2018/credentials#digestSRI"),
        ("@type", .str "https://www.w3.org/2018/credentials#sriString")]),
      ("mediaType", .obj [
        ("@id", .str "https://schema.org/encodingFormat")]),
      ("name", .str "https://schema.org/name"),
      ("VerifiableCredential", .obj [
        ("@id", .str "https://www.w3.org/2018/credentials#VerifiableCredential"),
        ("@context", .obj [
          ("@protected", .bool true),
          ("id", .str "@id"),
          ("type", .str "@type"),
          ("confidenceMethod", .obj [
            ("@id", .str "https://www.w3.org/2018/credentials#confidenceMethod"),
            ("@type", .str "@id")]),
          ("credentialSchema", .obj [
            ("@id", .str "https://www.w3.org/2018/credentials#credentialSchema"),
            ("@type", .str "@id")]),
          ("credentialStatus", .obj [
            ("@id", .str "https://www.w3.org/2018/credentials#credentialStatus"),
            ("@type", .str "@id")]),
          ("credentialSubject", .obj [
            ("@id", .str "https://www.w3.org/2018/credentials#credentialSubject"),
            ("@type", .str "@id")]),
          ("description", .str "https://schema.org/description"),
          ("evidence", .obj [
            ("@id", .str "https://www.w3.org/2018/credentials#evidence"),
            ("@type", .str "@id")]),
          ("issuer", .obj [
            ("@id", .str "https://www.w3.org/2018/credentials#issuer"),
            ("@type", .str "@id")]),
          ("name", .str "https://schema.org/name"),
          ("proof", .obj [
            ("@id", .str "https://w3id.org/security#proof"),
            ("@type", .str "@id"),
            ("@container", .str "@graph")]),
          ("refreshService", .obj [
            ("@id", .str "https://www.w3.org/2018/credentials#refreshService"),
            ("@type", .str "@id")]),
          ("relatedResource", .obj [
            ("@id", .str "https://www.w3.org/2018/credentials#relatedResource"),
            ("@type", .str "@id")]),
          ("renderMethod", .obj [
            ("@id", .str "https://www.w3.org/2018/credentials#renderMethod"),
            ("@type", .str "@id")]),
          ("termsOfUse", .obj [
            ("@id", .str "https://www.w3.org/2018/credentials#termsOfUse"),
            ("@type", .str "@id")]),
          ("validFrom", .obj [
            ("@id", .str "https://www.w3.org/2018/credentials#validFrom"),
            ("@type", .str "http://www.w3.org/2001/XMLSchema#dateTime")]),
          ("validUntil", .obj [
            ("@id", .str "https://www.w3.org/2018/credentials#validUntil"),
            ("@type", .str "http://www.w3.org/2001/XMLSchema#dateTime")])])]),
      ("EnvelopedVerifiableCredential", .str "https://www.w3.org/2018/credentials#EnvelopedVerifiableCredential"),
      ("VerifiablePresentation", .obj [
        ("@id", .str "https://www.w3.org/2018/credentials#VerifiablePresentation"),
        ("@context", .obj [
          ("@protected", .bool true),
          ("id", .str "@id"),
          ("type", .str "@type"),
          ("holder", .obj [
            ("@id", .str "https://www.w3.org/2018/credentials#holder"),
            ("@type", .str "@id")]),
          ("proof", .obj [
            ("@id", .str "https://w3id.org/security#proof"),
            ("@type", .str "@id"),
            ("@container", .str "@graph")]),
          ("termsOfUse", .obj [
            ("@id", .str "https://www.w3.org/2018/credentials#termsOfUse"),
            ("@type", .str "@id")]),
          ("verifiableCredential", .obj [
            ("@id", .str "https://www.w3.org/2018/credentials#verifiableCredential"),
            ("@type", .str "@id"),
            ("@container", .str "@graph"),
            ("@context", .null)])])]),
      ("EnvelopedVerifiablePresentation", .str "https://www.w3.org/2018/credentials#EnvelopedVerifiablePresentation"),
      ("JsonSchemaCredential", .str "https://www.w3.org/2018/credentials#JsonSchemaCredential"),
      ("JsonSchema", .obj [
        ("@id", .str "https://www.w3.org/2018/credentials#JsonSchema"),
        ("@context", .obj [
          ("@protected", .bool true),
          ("id", .str "@id"),
          ("type", .str "@type"),
          ("jsonSchema", .obj [
            ("@id", .str "https://www.w3.org/2018/credentials#jsonSchema"),
            ("@type", .str "@json")])])]),
      ("BitstringStatusListCredential", .str "https://www.w3.org/ns/credentials/status#BitstringStatusListCredential"),
      ("BitstringStatusList", .obj [
        ("@id", .str "https://www.w3.org/ns/credentials/status#BitstringStatusList"),
        ("@context", .obj [
          ("@protected", .bool true),
          ("id", .str "@id"),
          ("type", .str "@type"),
          ("encodedList", .obj [
            ("@id", .str "https://www.w3.org/ns/credentials/status#encodedList"),
            ("@type", .str "https://w3id.org/security#multibase")]),
          ("statusPurpose", .str "https://www.w3.org/ns/credentials/status#statusPurpose"),
          ("ttl", .str "https://www.w3.org/ns/credentials/status#ttl")])]),
      ("BitstringStatusListEntry", .obj [
        ("@id", .str "https://www.w3.org/ns/credentials/status#BitstringStatusListEntry"),
        ("@context", .obj [
          ("@protected", .bool true),
          ("id", .str "@id"),
          ("type", .str "@type"),
          ("statusListCredential", .obj [
            ("@id", .str "https://www.w3.org/ns/credentials/status#statusListCredential"),
            ("@type", .str "@id")]),
          ("statusListIndex", .str "https://www.w3.org/ns/credentials/status#statusListIndex"),
          ("statusPurpose", .str "https://www.w3.org/ns/credentials/status#statusPurpose"),
          ("statusMessage", .obj [
            ("@id", .str "https://www.w3.org/ns/credentials/status#statusMessage"),
            ("@context", .obj [
              ("@protected", .bool true),
              ("id", .str "@id"),
              ("type", .str "@type"),
              ("message", .str "https://www.w3.org/ns/credentials/status#message"),
              ("status", .str "https://www.w3.org/ns/credentials/status#status")])]),
          ("statusReference", .obj [
            ("@id", .str "https://www.w3.org/ns/credentials/status#statusReference"),
            ("@type", .str "@id")]),
          ("statusSize", .obj [
            ("@id", .str "https://www.w3.org/ns/credentials/status#statusSize"),
            ("@type", .str "https://www.w3.org/2001/XMLSchema#integer")])])]),
      ("DataIntegrityProof", .obj [
        ("@id", .str "https://w3id.org/security#DataIntegrityProof"),
        ("@context", .obj [
          ("@protected", .bool true),
          ("id", .str "@id"),
          ("type", .str "@type"),
          ("challenge", .str "https://w3id.org/security#challenge"),
          ("created", .obj [
            ("@id", .str "http://purl.org/dc/terms/created"),
            ("@type", .str "http://www.w3.org/2001/XMLSchema#dateTime")]),
          ("cryptosuite", .obj [
            ("@id", .str "https://w3id.org/security#cryptosuite"),
            ("@type", .str "https://w3id.org/security#cryptosuiteString")]),
          ("domain", .str "https://w3id.org/security#domain"),
          ("expires", .obj [
            ("@id", .str "https://w3id.org/security#expiration"),
            ("@type", .str "http://www.w3.org/2001/XMLSchema#dateTime")]),
          ("nonce", .str "https://w3id.org/security#nonce"),
          ("previousProof", .obj [
            ("@id", .str "https://w3id.org/security#previousProof"),
            ("@type", .str "@id")]),
          ("proofPurpose", .obj [
            ("@id", .str "https://w3id.org/security#proofPurpose"),
            ("@type", .str "@vocab"),
            ("@context", .obj [
              ("@protected", .bool true),
              ("id", .str "@id"),
              ("type", .str "@type"),
              ("assertionMethod", .obj [
                ("@id", .str "https://w3id.org/security#assertionMethod"),
                ("@type", .str "@id"),
                ("@container", .str "@set")]),
              ("authentication", .obj [
                ("@id", .str "https://w3id.org/security#authenticationMethod"),
                ("@type", .str "@id"),
                ("@container", .str "@set")]),
              ("capabilityDelegation", .obj [
                ("@id", .str "https://w3id.org/security#capabilityDelegationMethod"),
                ("@type", .str "@id"),
                ("@container", .str "@set")]),
              ("capabilityInvocation", .obj [
                ("@id", .str "https://w3id.org/security#capabilityInvocationMethod"),
                ("@type", .str "@id"),
                ("@container", .str "@set")]),
              ("keyAgreement", .obj [
                ("@id", .str "https://w3id.org/security#keyAgreementMethod"),
                ("@type", .str "@id"),
                ("@container", .str "@set")])])]),
          ("proofValue", .obj [
            ("@id", .str "https://w3id.org/security#proofValue"),
            ("@type", .str "https://w3id.org/security#multibase")]),
          ("verificationMethod", .obj [
            ("@id", .str "https://w3id.org/security#verificationMethod"),
            ("@type", .str "@id")])])]),
      ("...", .obj [
        ("@id", .str "https://www.iana.org/assignments/jwt#...")]),
      ("_sd", .obj [
        ("@id", .str "https://www.iana.org/assignments/jwt#_sd"),
        ("@type", .str "@json")]),
      ("_sd_alg", .obj [
        ("@id", .str "https://www.iana.org/assignments/jwt#_sd_alg")]),
      ("aud", .obj [
        ("@id", .str "https://www.iana.org/assignments/jwt#aud"),
        ("@type", .str "@id")]),
      ("cnf", .obj [
        ("@id", .str "https://www.iana.org/assignments/jwt#cnf"),
        ("@context", .obj [
          ("@protected", .bool true),
          ("kid", .obj [
            ("@id", .str "https://www.iana.org/assignments/jwt#kid"),
            ("@type", .str "@id")]),
          ("jwk", .obj [
            ("@id", .str "https://www.iana.org/assignments/jwt#jwk"),
            ("@type", .str "@json")])])]),
      ("exp", .obj [
        ("@id", .str "https://www.iana.org/assignments/jwt#exp"),
        ("@type", .str "https://www.w3.org/2001/XMLSchema#nonNegativeInteger")]),
      ("iat", .obj [
        ("@id", .str "https://www.iana.org/assignments/jwt#iat"),
        ("@type", .str "https://www.w3.org/2001/XMLSchema#nonNegativeInteger")]),
      ("iss", .obj [
        ("@id", .str "https://www.iana.org/assignments/jose#iss"),
        ("@type", .str "@id")]),
      ("jku", .obj [
        ("@id", .str "https://www.iana.org/assignments/jose#jku"),
        ("@type", .str "@id")]),
      ("kid", .obj [
        ("@id", .str "https://www.iana.org/assignments/jose#kid"),
        ("@type", .str "@id")]),
      ("nbf", .obj [
        ("@id", .str "https://www.iana.org/assignments/jwt#nbf"),
        ("@type", .str "https://www.w3.org/2001/XMLSchema#nonNegativeInteger")]),
      ("sub", .obj [
        ("@id", .str "https://www.iana.org/assignments/jose#sub"),
        ("@type", .str "@id")]),
      ("x5u", .obj [
        ("@id", .str "https://www.iana.org/assignments/jose#x5u"),
        ("@type", .str "@id")])])]

/-- How a term definition types its value (`@type` of an expanded term definition). -/
inductive Coercion where
  | none
  | id
  | vocab
  | json
  | datatype (iri : String)
  deriving Repr, BEq

/-- One term definition of a JSON-LD context. `scoped` is the type-scoped or property-scoped
context nested in the definition (`none` when absent); `innerNull` marks `"@context": null`. -/
structure TermDef where
  term : String
  iri : String
  coercion : Coercion
  container : Option String
  inner : Option (List TermDef)
  innerNull : Bool
  isProtected : Bool
  deriving Repr, BEq

namespace TermDef

/-- Reader for the `@type` entry of a term definition. -/
def coercionOf : Option Json → Coercion
  | some (.str "@id") => .id
  | some (.str "@vocab") => .vocab
  | some (.str "@json") => .json
  | some (.str s) => .datatype s
  | _ => .none

/-- Read the term definitions of a context object; `fuel` bounds the nesting of scoped
contexts.  `protectedByDefault` is the `@protected` flag of the enclosing context object
(JSON-LD: it makes every term of that context protected unless the term says otherwise). -/
def readContext : Nat → Json → List TermDef
  | 0, _ => []
  | n + 1, .obj kvs =>
    let prot : Bool := match kvs.find? (fun p => p.1 == "@protected") with
      | some (_, .bool b) => b | _ => false
    kvs.filterMap (fun p =>
      if startsWith p.1 "@" then none
      else match p.2 with
        | .str s => some { term := p.1, iri := s, coercion := .none, container := none,
                           inner := none, innerNull := false, isProtected := prot }
        | .obj _ =>
          let d := p.2
          let own : Option Bool := match d.get? "@protected" with | some (.bool b) => some b | _ => none
          some { term := p.1,
                 iri := (d.get? "@id").bind Json.asStr? |>.getD "",
                 coercion := coercionOf (d.get? "@type"),
                 container := (d.get? "@container").bind Json.asStr?,
                 inner := match d.get? "@context" with
                   | some c@(.obj _) => some (readContext n c)
                   | _ => none,
                 innerNull := match d.get? "@context" with | some .null => true | _ => false,
                 isProtected := own.getD prot }
        | _ => none)
  | _, _ => []

end TermDef

/-- The term table of the base context. -/
def baseTerms : List TermDef :=
  match baseContextJson.get? "@context" with
  | some c => TermDef.readContext 6 c
  | none => []

/-- The definition of `t` at the top level of the base context. -/
def baseTerm? (t : String) : Option TermDef := baseTerms.find? (fun d => d.term == t)

/-- The terms defined in the scoped context of the term `t` (a type name such as
`VerifiableCredential`). -/
def innerTerms (t : String) : List TermDef :=
  match baseTerm? t with
  | some d => d.inner.getD []
  | none => []

/-- Names of the top-level terms. -/
def baseTermNames : List String := baseTerms.map (·.term)

/-- Names of all terms, top level and scoped, without duplicates. -/
def allBaseTermNames : List String :=
  (baseTermNames ++ baseTerms.flatMap (fun d => (d.inner.getD []).flatMap
      (fun e => e.term :: (e.inner.getD []).map (·.term)))).eraseDups

/-- `allBaseTermNames` written out (kernel evaluation of the reader on the whole context file
is slow, so the checks use this literal; the equation below is proved by evaluation). -/
def allBaseTermNamesLit : List String :=
  ["id",
   "type",
   "description",
   "digestMultibase",
   "digestSRI",
   "mediaType",
   "name",
   "VerifiableCredential",
   "EnvelopedVerifiableCredential",
   "VerifiablePresentation",
   "EnvelopedVerifiablePresentation",
   "JsonSchemaCredential",
   "JsonSchema",
   "BitstringStatusListCredential",
   "BitstringStatusList",
   "BitstringStatusListEntry",
   "DataIntegrityProof",
   "...",
   "_sd",
   "_sd_alg",
   "aud",
   "cnf",
   "exp",
   "iat",
   "iss",
   "jku",
   "kid",
   "nbf",
   "sub",
   "x5u",
   "confidenceMethod",
   "credentialSchema",
   "credentialStatus",
   "credentialSubject",
   "evidence",
   "issuer",
   "proof",
   "refreshService",
   "relatedResource",
   "renderMethod",
   "termsOfUse",
   "validFrom",
   "validUntil",
   "holder",
   "verifiableCredential",
   "jsonSchema",
   "encodedList",
   "statusPurpose",
   "ttl",
   "statusListCredential",
   "statusListIndex",
   "statusMessage",
   "message",
   "status",
   "statusReference",
   "statusSize",
   "challenge",
   "created",
   "cryptosuite",
   "domain",
   "expires",
   "nonce",
   "previousProof",
   "proofPurpose",
   "assertionMethod",
   "authentication",
   "capabilityDelegation",
   "capabilityInvocation",
   "keyAgreement",
   "proofValue",
   "verificationMethod",
   "jwk"]

theorem allBaseTermNamesLit_eq : allBaseTermNamesLit = allBaseTermNames := by decide

/-- JSON-LD 1.1 (protected term redefinition): a context may repeat a protected term only with
an identical definition (the `@protected` flag itself is ignored in the comparison). -/
def TermDef.same : Nat → TermDef → TermDef → Bool
  | 0, _, _ => false
  | n + 1, a, b =>
    a.iri == b.iri && a.coercion == b.coercion && a.container == b.container
      && a.innerNull == b.innerNull
      && (match a.inner, b.inner with
          | none, none => true
          | some xs, some ys =>
            xs.length == ys.length
              && (xs.zip ys).all (fun p => p.1.term == p.2.term && TermDef.same n p.1 p.2)
          | _, _ => false)

def sameDefinition (a b : TermDef) : Bool := TermDef.same 6 a b

/-- Terms of an inline context object that redefine a protected term of the base context
differently (section 5.2 note "Term redefinition is not allowed"). -/
def protectedRedefinitions (inline : Json) : List String :=
  (TermDef.readContext 6 inline).filterMap (fun d =>
    match baseTerm? d.term with
    | some b => if b.isProtected && !sameDefinition b d then some d.term else none
    | none => none)

/-- The IRI to which `term` expands at the top level (aliases `id`/`type` give keywords). -/
def baseIri (term : String) : Option String := (baseTerm? term).map (·.iri)

end Owl2Verify.SemWeb.Full.VerifiableCredentials
