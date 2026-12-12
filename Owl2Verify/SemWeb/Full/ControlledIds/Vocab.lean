import Owl2Verify.SemWeb.Full.ControlledIds.Algorithms
/-!
# Controlled Identifiers v1.0, Section 4: contexts and vocabularies

* 4.1 the vocabulary namespace and its URL forms (`vocabUrlForms`), the media type table;
* 4.2 the JSON-LD context URL, its hash, and the "already resolved" rule (`ContextPinned`);
  the term definitions of the context file (`cidContextTerms`, from
  https://www.w3.org/ns/cid/v1 as fetched, whose SHA-256 matched the stated digest);
* 4.2.1 context injection (`injectContext`).
Hash functions and HTTP content negotiation are parameters.
-/

namespace Owl2Verify.SemWeb.Full.ControlledIds

/-! ## 4.1 Vocabulary -/

/-- 4.1 "For any TERM, the relevant URL is of the form https://w3id.org/security#TERM or
https://w3id.org/security#TERMmethod." -/
def vocabUrlForms (term : String) : List String :=
  [securityNs ++ term, securityNs ++ term ++ "method"]

/-- 4.1 media type table: "application/ld+json The vocabulary in JSON-LD format ...
SHA2-256 Digest: 0824...8245", "text/turtle ... 9a5b...2b37", "text/html ... dadc...0422". -/
def vocabularyRepresentations : List (String × String) :=
  [("application/ld+json", "082434d5b742418753bbc5d593f93b66d4f1ccf1c627417c0caa2dea40728245"),
   ("text/turtle", "9a5ba1e23f54b9adc9c39429f5eb3bd672cb392495cc4159561462921e012b37"),
   ("text/html", "dadc810b5bb2c01a3caf276dc03a7c826311cddfefe86160a8c7d34704f50422")]

/-- Delegated: HTTP dereferencing with content negotiation, and SHA-256 (hex). -/
structure Web where
  get : String → String → Option String
  sha256Hex : String → String

/-- 4.1: the vocabulary served at the namespace URL for each media type has the stated
digest. -/
def VocabularyAsStated (W : Web) : Prop :=
  ∀ e ∈ vocabularyRepresentations, ∃ body, W.get securityNs e.1 = some body ∧ W.sha256Hex body = e.2

/-! ## 4.2 JSON-LD context -/

/-- 4.2 "URL: https://www.w3.org/ns/cid/v1" -/
def cidContextUrl : String := "https://www.w3.org/ns/cid/v1"

/-- 4.2 "SHA2-256 Digest: ea216ecc1cb02cd39b693dba2250141e270ba0bf95890be107dd9a9e8e43de85" -/
def cidContextDigest : String :=
  "ea216ecc1cb02cd39b693dba2250141e270ba0bf95890be107dd9a9e8e43de85"

/-- A JSON-LD document loader (delegated to JSON-LD 1.1). -/
abbrev DocumentLoader := String → Option String

/-- 4.2 "Implementations that perform JSON-LD processing MUST treat the following JSON-LD
context URL as already resolved, where the resolved document matches the corresponding hash
value": the loader returns, for the context URL, a document with the stated digest, without
a network request (the "without" is not observable here). -/
def ContextPinned (W : Web) (load : DocumentLoader) : Prop :=
  ∃ body, load cidContextUrl = some body ∧ W.sha256Hex body = cidContextDigest

/-- Scope of a term definition in the context file. -/
inductive TermScope where
  | top
  | service
  | multikey
  | jsonWebKey
  deriving DecidableEq, Repr

/-- The term definitions of the context file (`@protected` everywhere), with the IRI each
term expands to.  `id` and `type` map to the keywords `@id` and `@type`. -/
def cidContextTerms : List (TermScope × String × String) :=
  [ (.top, "id", "@id"), (.top, "type", "@type"),
    (.top, "alsoKnownAs", "https://www.w3.org/ns/activitystreams#alsoKnownAs"),
    (.top, "assertionMethod", "https://w3id.org/security#assertionMethod"),
    (.top, "authentication", "https://w3id.org/security#authenticationMethod"),
    (.top, "capabilityDelegation", "https://w3id.org/security#capabilityDelegationMethod"),
    (.top, "capabilityInvocation", "https://w3id.org/security#capabilityInvocationMethod"),
    (.top, "controller", "https://w3id.org/security#controller"),
    (.top, "keyAgreement", "https://w3id.org/security#keyAgreementMethod"),
    (.top, "service", "https://www.w3.org/ns/did#service"),
    (.top, "verificationMethod", "https://w3id.org/security#verificationMethod"),
    (.top, "Multikey", "https://w3id.org/security#Multikey"),
    (.top, "JsonWebKey", "https://w3id.org/security#JsonWebKey"),
    (.service, "id", "@id"), (.service, "type", "@type"),
    (.service, "serviceEndpoint", "https://www.w3.org/ns/did#serviceEndpoint"),
    (.multikey, "id", "@id"), (.multikey, "type", "@type"),
    (.multikey, "controller", "https://w3id.org/security#controller"),
    (.multikey, "revoked", "https://w3id.org/security#revoked"),
    (.multikey, "expires", "https://w3id.org/security#expiration"),
    (.multikey, "publicKeyMultibase", "https://w3id.org/security#publicKeyMultibase"),
    (.multikey, "secretKeyMultibase", "https://w3id.org/security#secretKeyMultibase"),
    (.jsonWebKey, "id", "@id"), (.jsonWebKey, "type", "@type"),
    (.jsonWebKey, "controller", "https://w3id.org/security#controller"),
    (.jsonWebKey, "revoked", "https://w3id.org/security#revoked"),
    (.jsonWebKey, "expires", "https://w3id.org/security#expiration"),
    (.jsonWebKey, "publicKeyJwk", "https://w3id.org/security#publicKeyJwk"),
    (.jsonWebKey, "secretKeyJwk", "https://w3id.org/security#secretKeyJwk") ]

/-- The terms this document defines (Sections 2 and 4.3.1), other than `id` and `type`. -/
def definedTerms : List String :=
  ["controller", "alsoKnownAs", "service", "serviceEndpoint", "verificationMethod",
   "authentication", "assertionMethod", "keyAgreement", "capabilityInvocation",
   "capabilityDelegation", "expires", "revoked", "Multikey", "publicKeyMultibase",
   "secretKeyMultibase", "JsonWebKey", "publicKeyJwk", "secretKeyJwk"]

/-- The IRI the context gives a term (first definition found, any scope). -/
def contextIri (term : String) : Option String :=
  (cidContextTerms.find? (fun e => e.2.1 == term)).map (·.2.2)

/-- 4.1 holds for a term when its context IRI has one of the two stated forms. -/
def vocabFormOk (term : String) : Bool :=
  match contextIri term with
  | some iri => (vocabUrlForms term).contains iri
  | none => false

/-- The defined terms whose context IRI has neither 4.1 form: `alsoKnownAs` (ActivityStreams
namespace), `service` and `serviceEndpoint` (DID namespace), the five relationships (the
context uses `...Method` with a capital M, 4.1 says `TERMmethod`; `assertionMethod` passes
as `TERM`), and `expires` (`#expiration`).  See Observations. -/
theorem vocab_form_failures :
    definedTerms.filter (fun t => !vocabFormOk t) =
      ["alsoKnownAs", "service", "serviceEndpoint", "authentication", "keyAgreement",
       "capabilityInvocation", "capabilityDelegation", "expires"] := by
  decide

/-- 4.1 "Implementations that use RDF processing and rely on this specification MUST use
these URLs": an RDF mapping of terms conforms when it agrees with the context. -/
def RdfMappingConforms (m : String → Option String) : Prop :=
  ∀ t ∈ definedTerms, m t = contextIri t

/-! ## 4.2.1 Context Injection -/

/-- Keys used as terms anywhere in a value; the values of `publicKeyJwk` and `secretKeyJwk`
are JSON literals (`@json` in the context) and are not searched. -/
def termsUsedFuel : Nat → Value → List String
  | 0, _ => []
  | n + 1, .obj kvs =>
    kvs.flatMap (fun (k, v) =>
      if k == "@context" then []
      else k :: (if k == "publicKeyJwk" || k == "secretKeyJwk" then [] else termsUsedFuel n v))
  | n + 1, .arr xs => xs.flatMap (termsUsedFuel n)
  | _, _ => []

/-- Terms used in a document (nesting depth up to 16, enough for the document's examples;
modelling note). -/
def termsUsed (doc : Value) : List String := termsUsedFuel 16 doc

/-- The contexts listed in an `@context` value (strings only; embedded contexts are not
modelled). -/
def contextUrls : Option Value → List String
  | some (.str s) => [s]
  | some (.arr xs) => xs.filterMap Value.asStr?
  | _ => []

/-- Terms defined by a known context: the `cid/v1` context's terms; others through
`known`. -/
def contextDefines (known : String → List String) (ctx : String) : List String :=
  if ctx == cidContextUrl then cidContextTerms.map (·.2.1) else known ctx

/-- Are all terms of the document mapped by the contexts it lists? -/
def termsMapped (known : String → List String) (doc : Value) : Bool :=
  let defs := (contextUrls (doc.get? "@context")).flatMap (contextDefines known)
  (termsUsed doc).all (fun t => defs.contains t)

/-- 4.2.1 "if an @context property is not provided in the document or the terms used in the
document are not mapped by existing values in the @context property, implementations MUST
inject or append an @context property with a value of https://www.w3.org/ns/cid/v1": a
missing `@context` is injected; an existing one gets the context appended. -/
def injectContext (known : String → List String) (doc : Value) : Value :=
  match doc.get? "@context" with
  | none => doc.insert "@context" (.str cidContextUrl)
  | some c =>
    if termsMapped known doc then doc
    else match c with
      | .arr xs => doc.insert "@context" (.arr (xs ++ [.str cidContextUrl]))
      | other => doc.insert "@context" (.arr [other, .str cidContextUrl])

/-- Injection into a document without `@context` sets it to the `cid/v1` context. -/
theorem injectContext_absent (known : String → List String) (kvs : List (String × Value))
    (h : (Value.obj kvs).get? "@context" = none) :
    (injectContext known (.obj kvs)).get? "@context" = some (.str cidContextUrl) := by
  have hk : kvs.any (fun p => p.1 == "@context") = false := by
    simp only [Value.get?, Option.map_eq_none_iff, List.find?_eq_none] at h
    simpa using h
  have hf : List.find? (fun p => p.1 == "@context") kvs = none := by
    simp only [Value.get?, Option.map_eq_none_iff] at h
    exact h
  simp [injectContext, Value.insert, hk, Value.get?, hf]

end Owl2Verify.SemWeb.Full.ControlledIds
